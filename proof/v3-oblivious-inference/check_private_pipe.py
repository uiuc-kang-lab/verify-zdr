"""Exercise ordinary single-writer private pipe cuts through the V3 byte bound."""
import array
import fcntl
import os
import platform
import select
import termios
import threading
import time
from pathlib import Path


def check_read(reader, demand, expected):
    """None denotes EAGAIN, while empty bytes denote a returned zero."""
    try:
        result = os.read(reader, demand)
    except BlockingIOError:
        result = None
    if result != expected:
        raise ValueError(f"unexpected pipe outcome for demand {demand}: {result!r}")
    return result


def check_metadata(reader, pending, closed):
    count = array.array("i", [0])
    fcntl.ioctl(reader, termios.FIONREAD, count, True)
    poll = select.poll()
    poll.register(reader, select.POLLIN)
    expected = (select.POLLIN if pending else 0) | (select.POLLHUP if closed else 0)
    events = poll.poll(0)
    if count[0] != pending or events != ([(reader, expected)] if expected else []):
        raise ValueError(f"pipe metadata mismatch for {pending=} and {closed=}")


def check_close(body):
    for size in range(len(body)+1):
        reader, writer = os.pipe()
        try:
            os.set_blocking(reader, False)
            check_read(reader, 0, b"")
            check_read(reader, 1, None)
            if os.write(writer, body[:size]) != size:
                raise ValueError("short bounded write")
            check_metadata(reader, size, False)
            os.close(writer)
            writer = None
            check_metadata(reader, size, True)
            check_read(reader, 0, b"")
            split = size//2
            check_read(reader, split, body[:split])
            check_read(reader, 256, body[split:size])
            check_read(reader, 1, b"")
            check_metadata(reader, 0, True)
        finally:
            if writer is not None:
                os.close(writer)
            os.close(reader)


def check_page_admission(body):
    """Occupy every pipe slot and control the append space in the last one."""
    page = os.sysconf("SC_PAGE_SIZE")
    reader, writer = os.pipe()
    try:
        os.set_blocking(writer, False)
        capacity = 0
        while True:
            try:
                count = os.write(writer,bytes(page))
            except BlockingIOError:
                break
            if count != page:
                raise ValueError("incomplete initial page")
            capacity += count
        if capacity < 2*page or len(body) >= page:
            raise ValueError("unexpected page geometry")
        check_read(reader,capacity,bytes(capacity))
        poll = select.poll()
        poll.register(writer, select.POLLOUT)
        cases = 0
        merged_without_pollout = 0
        for slack in range(len(body)+1):
            filler = bytes(capacity-slack)
            for size in range(1,len(body)+1):
                for drained in (0,page-1,page):
                    if os.write(writer,filler) != len(filler):
                        raise ValueError("could not establish full-slot layout")
                    check_read(reader,drained,filler[:drained])
                    writable = bool(poll.poll(0))
                    if writable != (drained == page):
                        raise ValueError("unexpected public writability result")
                    try:
                        written = os.write(writer,body[:size])
                    except BlockingIOError:
                        written = 0
                    expected = size if size <= slack or drained == page else 0
                    if written != expected:
                        raise ValueError(f"admission mismatch at slack={slack}, size={size}, drained={drained}")
                    check_read(reader,capacity,filler[drained:] + body[:written])
                    cases += 1
                    merged_without_pollout += int(written > 0 and not writable)
        print(f"{cases} page-layout cases checked, {merged_without_pollout} writes admitted without POLLOUT")
    finally:
        os.close(writer)
        os.close(reader)


def check_sleeping_writer(reader, writer, capacity, page, body):
    """Observe this process's own blocking writer before releasing a pipe slot."""
    os.set_blocking(writer, True)
    if os.write(writer, bytes(capacity)) != capacity:
        raise ValueError("incomplete blocking-writer fixture")
    result = []
    worker = threading.Thread(target=lambda: result.append(os.write(writer, body)), daemon=True)
    worker.start()
    # Pin the observations to a real pending write. This replay requires
    # Linux procfs access to the test process's own wait-channel names.
    wchan = Path(f"/proc/self/task/{worker.native_id}/wchan")
    def wait_for_pipe():
        deadline = time.monotonic()+5
        while worker.is_alive() and time.monotonic()<deadline:
            if "pipe_write" in wchan.read_text():
                return
            time.sleep(0.001)
        raise ValueError("could not establish a sleeping pipe writer")
    wait_for_pipe()
    check_read(reader, 256, bytes(256))
    wait_for_pipe()
    check_read(reader, page-256, bytes(page-256))
    worker.join(timeout=5)
    if worker.is_alive() or result != [len(body)]:
        raise ValueError("bounded writer failed to finish after a slot was freed")
    check_read(reader, capacity, bytes(capacity-page)+body)


def check_write_skew(body):
    """Compare two real read streams while only the first contains the answer."""
    left, left_writer = os.pipe()
    right, right_writer = os.pipe()
    try:
        for reader in (left,right):
            os.set_blocking(reader,False)
        cases = 0
        for prefix_size in range(257):
            prefix = bytes([251])*prefix_size
            first = prefix_size//2
            for size in range(257):
                answer = body[:size]
                for offset in (-1,0,1):
                    last = max(0,prefix_size-first+offset)
                    early = prefix+answer
                    if os.write(left_writer,early)!=len(early) or os.write(right_writer,prefix)!=prefix_size:
                        raise ValueError("incomplete private pipe setup")
                    if offset == 0:
                        check_metadata(left, len(early), False)
                        check_metadata(right, prefix_size, False)
                    check_read(left,first,prefix[:first])
                    check_read(right,first,prefix[:first])
                    early_chunk = early[first:first+last]
                    late_chunk = prefix[first:first+last]
                    x = check_read(left, last, early_chunk if early_chunk or last == 0 else None)
                    y = check_read(right, last, late_chunk if late_chunk or last == 0 else None)
                    matched = x==y
                    if matched != (size==0 or first+last<=prefix_size):
                        raise ValueError("unexpected admission-skew observation")
                    if os.write(right_writer,answer)!=size:
                        raise ValueError("late answer write did not complete")
                    remaining_l = early[first+len(x or b""):]
                    remaining_r = prefix[first+len(y or b""):]+answer
                    if matched and remaining_l!=remaining_r:
                        raise ValueError("inconsistent remaining bytes at catch-up")
                    check_read(left,1024,remaining_l or None)
                    check_read(right,1024,remaining_r or None)
                    cases += 1
        print(f"{cases} paired write-skew histories checked")
    finally:
        for fd in (left,left_writer,right,right_writer):
            os.close(fd)


def check_catch_up_pages(body):
    """Compare subsequent ordinary writes after the delayed answer catches up."""
    page = os.sysconf("SC_PAGE_SIZE")
    # Linux UAPI command, including host Python builds that omit the name.
    set_pipe_size = getattr(fcntl, "F_SETPIPE_SZ", 1031)
    prefix = bytes(page - len(body))
    cases = 0
    for size in range(1, len(body) + 1):
        answer = body[:size]
        for unread in (0, 1):
            admitted = []
            for early in (True, False):
                reader, writer = os.pipe()
                try:
                    if fcntl.fcntl(writer, set_pipe_size, page) != page:
                        raise ValueError("could not establish a one-slot pipe")
                    os.set_blocking(writer, False)
                    if os.write(writer, prefix) != len(prefix):
                        raise ValueError("incomplete old prefix")
                    if early and os.write(writer, answer) != size:
                        raise ValueError("early answer was not admitted")
                    consumed = len(prefix) - unread
                    check_read(reader, consumed, prefix[:consumed])
                    if not early and os.write(writer, answer) != size:
                        raise ValueError("late answer was not admitted")
                    pending = prefix[consumed:] + answer
                    check_metadata(reader, len(pending), False)
                    try:
                        written = os.write(writer, body)
                    except BlockingIOError:
                        written = 0
                    admitted.append(written)
                    check_read(reader, page, pending + body[:written])
                finally:
                    os.close(writer)
                    os.close(reader)
            expected = [0, 0 if unread else len(body)]
            if admitted != expected:
                raise ValueError(f"page catch-up mismatch for {size=}, {unread=}, {admitted=}")
            cases += 1
    print(f"{cases} paired page catch-up cases checked")


def check_last_writer(body):
    page = os.sysconf("SC_PAGE_SIZE")
    prefix = bytes(page - len(body))
    for size in range(1, len(body) + 1):
        answer = body[:size]
        for early in (True, False):
            reader, writer = os.pipe()
            try:
                os.set_blocking(reader, False)
                with os.fdopen(os.dup(writer), "wb", buffering=0) as duplicate:
                    if os.write(writer, prefix) != len(prefix):
                        raise ValueError("incomplete prefix")
                    if not early:
                        check_read(reader, len(prefix), prefix)
                    if duplicate.write(answer) != size:
                        raise ValueError("incomplete answer")
                    if early:
                        check_read(reader, len(prefix), prefix)
                check_metadata(reader, size, False)
                split = size // 2
                check_read(reader, split, answer[:split])
                os.close(writer)
                writer = None
                check_metadata(reader, size - split, True)
                check_read(reader, len(body), answer[split:])
                check_metadata(reader, 0, True)
                check_read(reader, 1, b"")
            finally:
                if writer is not None:
                    os.close(writer)
                os.close(reader)
    print(f"{len(body)} paired reader histories through duplicate close and last close checked")


def check_writer_gate(body):
    for size in range(len(body) + 1):
        answer = body[:size]
        for holder_first in (False, True):
            reader, writer = os.pipe()
            holder = os.dup(writer)
            try:
                os.set_blocking(reader, False)
                if os.write(writer, answer) != size:
                    raise ValueError("incomplete answer")
                if holder_first:
                    os.close(holder)
                    holder = None
                else:
                    os.close(writer)
                    writer = None
                check_metadata(reader, size, False)
                check_read(reader, len(body), answer if size else None)
                check_metadata(reader, 0, False)
                check_read(reader, 1, None)
                if holder_first:
                    os.close(writer)
                    writer = None
                else:
                    os.close(holder)
                    holder = None
                check_metadata(reader, 0, True)
                check_read(reader, 1, b"")
            finally:
                for fd in (reader, writer, holder):
                    if fd is not None:
                        os.close(fd)
    print(f"{2*(len(body)+1)} holder/application close orders and answer lengths checked")


def check():
    reader, writer = os.pipe()
    try:
        pipe_buf = os.fpathconf(writer, "PC_PIPE_BUF")
        if pipe_buf < 256:
            raise ValueError("pipe cannot support the bounded writer")
        os.set_blocking(reader, False)
        os.set_blocking(writer, False)
        filler = bytes(pipe_buf)
        capacity = 0
        while True:
            try:
                written = os.write(writer, filler)
            except BlockingIOError:
                break
            if written != pipe_buf:
                raise ValueError("short filler write")
            capacity += written
        body = bytes(range(256))
        for size in range(1, 257):
            try:
                os.write(writer, body[:size])
            except BlockingIOError:
                continue
            raise ValueError("full pipe admitted a bounded write")
        # A partial drain of the head page can leave every kernel pipe slot
        # occupied, even with enough nominal capacity for the whole record.
        page_size = os.sysconf("SC_PAGE_SIZE")
        if not 256 < page_size <= capacity:
            raise ValueError("unexpected fixture pipe dimensions")
        check_read(reader, 256, bytes(256))
        try:
            os.write(writer, body)
        except BlockingIOError:
            pass
        else:
            raise ValueError("partial head-page drain admitted the test write")
        check_read(reader, page_size-256, bytes(page_size-256))
        if os.write(writer, body) != len(body):
            raise ValueError("released pipe slot did not admit the entire answer")
        check_read(reader, capacity, bytes(capacity-page_size) + body)

        check_sleeping_writer(reader, writer, capacity, page_size, body)
        os.set_blocking(writer, True)  # normal client descriptor
        for size in range(257):
            expected = body[:size]
            for first in range(257):
                if os.write(writer, expected) != size:
                    raise ValueError("short bounded write")
                for limit, chunk in ((first, expected[:first]), (256, expected[first:])):
                    check_read(reader, limit, chunk if chunk or limit == 0 else None)
        check_close(body)
        check_page_admission(body)
        check_write_skew(body)
        check_catch_up_pages(body)
        check_last_writer(body)
        check_writer_gate(body)
        print(f"Linux {platform.release()}, PIPE_BUF={pipe_buf}, capacity={capacity}")
        print("256 full-pipe refusals and 66049 answer-length/read-capacity pairs and 257 close-and-drain cases checked")
    finally:
        os.close(writer)
        os.close(reader)


if __name__ == "__main__":
    check()
