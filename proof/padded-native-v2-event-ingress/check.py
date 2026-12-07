"""Exercise ingress with the actual collector writer and Linux anonymous pipes."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "padded-native-v2-live-events"))
import collector
import ingress

ADDR = (1 << 64) - 1


@contextmanager
def session(address=ADDR):
    reader, prompt, completion = ingress.open_session(address)
    writers = [prompt, completion]
    try:
        collector.channels(*writers)
        yield reader, writers
    finally:
        reader.stop()
        for fd in writers:
            if fd is not None:
                os.close(fd)


def close_writer(writers, index):
    os.close(writers[index])
    writers[index] = None


def require(condition, label):
    if not condition:
        raise ValueError(label)


def reject(call, message):
    try:
        call()
    except ingress.NoticeProtocolError as error:
        require(str(error) == message, str(error))
    else:
        raise ValueError("negative control accepted")


def single_bytes(reader, size, expected):
    for _ in range(size - 1):
        require(reader(1) is None, "partial frame produced a notice")
    require(reader(1) == expected, "different exact collector notice")


def inherited_writer():
    with session() as (reader, writers):
        require(reader.poll_prompt() is None, "would-block before prompt produced a notice")
        pid = os.fork()
        if pid == 0:
            success = 1
            try:
                reader.stop()
                collector.publish(collector.PromptNotice(ADDR, True), *writers)
                collector.publish(collector.LocalCompletion(ADDR), *writers)
                success = 0
            finally:
                os._exit(success)
        close_writer(writers, 0)
        close_writer(writers, 1)
        child, status = os.waitpid(pid, 0)
        require(child == pid and os.waitstatus_to_exitcode(status) == 0, "collector writer failed")
        require(reader.poll_completion() is None, "internal completion bypassed prior prompt")
        prompt_size = len(f'{{"address":{ADDR},"accepted":true}}\n')
        completion_size = len(f'{{"address":{ADDR},"local_complete":true}}\n')
        single_bytes(reader.poll_prompt, prompt_size, collector.PromptNotice(ADDR, True))
        single_bytes(reader.poll_completion, completion_size, collector.LocalCompletion(ADDR))
        require(reader.poll_prompt() is None and reader.poll_completion() is None, "EOF produced a notice")
        return prompt_size - 1 + completion_size - 1


def duplicates():
    with session(address=1) as (reader, writers):
        first = collector.PromptNotice(1, True)
        collector.publish(first, *writers)
        collector.publish(collector.PromptNotice(1, False), *writers)
        require(reader.poll_prompt() == first, "coalesced duplicate changed the first notice")
        reject(reader.poll_prompt, "duplicate prompt notice")
        reject(reader.poll_prompt, "retired notice channel")
        marker = collector.LocalCompletion(1)
        collector.publish(marker, *writers)
        collector.publish(marker, *writers)
        require(reader.poll_completion() == marker, "coalesced marker changed first completion")
        reject(reader.poll_completion, "duplicate local completion")


def cross_channels():
    with session(address=2) as (reader, writers):
        collector.publish(collector.LocalCompletion(2), *reversed(writers))
        reject(reader.poll_prompt, "invalid or misaddressed notice")
    with session(address=2) as (reader, writers):
        prompt = collector.PromptNotice(2, True)
        collector.publish(prompt, *writers)
        require(reader.poll_prompt() == prompt, "true prompt was lost")
        collector.publish(prompt, *reversed(writers))
        reject(reader.poll_completion, "invalid or misaddressed notice")


def cross_address():
    with session(address=3) as (left, lw), session(address=4) as (right, rw):
        wrong = collector.PromptNotice(3, True)
        collector.publish(wrong, *rw)
        reject(right.poll_prompt, "invalid or misaddressed notice")
        collector.publish(wrong, *lw)
        require(left.poll_prompt() == wrong, "own addressed prompt was lost")
        collector.publish(collector.LocalCompletion(4), *lw)
        reject(left.poll_completion, "invalid or misaddressed notice")


def missing_acceptance():
    with session(address=5) as (reader, writers):
        prompt = collector.PromptNotice(5, False)
        collector.publish(prompt, *writers)
        require(reader.poll_prompt() == prompt, "actual false was not delivered")
        collector.publish(collector.LocalCompletion(5), *writers)
        reject(reader.poll_completion, "local completion without accepted prompt")
    with session(address=6) as (reader, writers):
        close_writer(writers, 0)
        require(reader.poll_prompt() is None, "empty EOF fabricated a false notice")
        collector.publish(collector.LocalCompletion(6), *writers)
        reject(reader.poll_completion, "local completion without accepted prompt")


def malformed():
    vectors = (
        b'\n', b'{"address":7,"accepted":1}\n', b'{"address":7,"accepted":true,"accepted":false}\n',
        b'{"address":7,"accepted":false,"reason":1}\n', b'{"address":7,"accepted":true}\r\n',
        b'{"address":07,"accepted":true}\n', b'\xff\n',
    )
    for wire in vectors:
        with session(address=7) as (reader, writers):
            os.write(writers[0], wire)
            reject(reader.poll_prompt, "invalid or misaddressed notice")
    with session(address=7) as (reader, writers):
        os.write(writers[0], b"a" * ingress.MAX_FRAME)
        reject(reader.poll_prompt, "oversized notice")
    with session(address=7) as (reader, writers):
        prompt = collector.PromptNotice(7, True)
        collector.publish(prompt, *writers)
        require(reader.poll_prompt() == prompt, "true prompt was lost")
        os.write(writers[1], b'{"address":7,"local_complete":false}\n')
        reject(reader.poll_completion, "invalid or misaddressed notice")
        require(reader.poll_prompt() is None, "private parser failure changed prompt output")
    return len(vectors) + 2


def partial_and_stopped():
    with session(address=8) as (reader, writers):
        os.write(writers[0], b'{"address":8')
        require(reader.poll_prompt() is None, "partial fragment produced a value")
        require(reader.poll_prompt() is None, "would-block discarded the partial frame")
        os.write(writers[0], b',"accepted":true}\n')
        require(reader.poll_prompt() == collector.PromptNotice(8, True), "partial was not rejoined")
    with session(address=9) as (reader, writers):
        os.write(writers[0], b'{"address":9')
        close_writer(writers, 0)
        require(reader.poll_prompt() is None, "partial EOF fabricated a notice")
        reject(reader.poll_prompt, "truncated notice")
    with session(address=10) as (reader, writers):
        collector.publish(collector.PromptNotice(10, True), *writers)
        require(reader.poll_prompt(1) is None, "early fragment produced a notice")
        reader.stop()
        require(reader.poll_prompt() is None and reader.poll_completion() is None,
                "stop published outstanding input")


def reader_binding():
    original, writer = os.pipe()
    try:
        os.set_blocking(original, False)
        alias = os.dup(original)
        try:
            for prompt, completion in ((original, alias), (original, writer)):
                try:
                    ingress.NoticeIngress(11, prompt, completion)
                except ValueError:
                    pass
                else:
                    raise ValueError("notice readers accepted an alias or writer")
        finally:
            os.close(alias)
    finally:
        os.close(writer)
        os.close(original)


def main():
    partials = inherited_writer()
    duplicates()
    cross_channels()
    cross_address()
    missing_acceptance()
    malformed_count = malformed()
    partial_and_stopped()
    reader_binding()
    paths = [HERE / "check.py", HERE / "ingress.py", Path(collector.__file__),
             HERE.parent / "padded-native-v2-event-source/event_source.py"]
    return {
        "uses_actual_collector_writer": True, "live_x86_witness": False,
        "one_byte_partial_polls": partials, "malformed_controls": malformed_count,
        "controls": ["duplicate events", "crossed channels", "crossed addresses",
                     "completion without an accepted prompt", "retired parser",
                     "aliased or write-side reader descriptors",
                     "split frames across would-block", "EOF with a partial frame",
                     "stop with a partial frame"],
        "inputs_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in paths},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
