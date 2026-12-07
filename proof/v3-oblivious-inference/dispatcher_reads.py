"""Record ordered reads from the genuine client or protected reference stdout pipe."""
from bisect import bisect_right
import errno
import fcntl
import io
import os
import select
import struct
import termios
import time


_PIPE_COUNT = struct.Struct("i")
_EMPTY_COUNT = bytes(_PIPE_COUNT.size)
_READABLE_OR_CLOSED = select.POLLIN | select.POLLHUP


def demand(index):
    return (1,3)[index] if index<2 else 1024


def ready_mask(cursor,hangup_cursor,final_length):
    if cursor<hangup_cursor:
        return select.POLLIN
    return select.POLLHUP | (select.POLLIN if cursor<final_length else 0)


def collect_stream(stream,deadline,report,count_before_wait=False):
    samples=[]
    total=0
    count_start=queued=None
    poller=select.poll()
    fd=stream.fileno()
    poller.register(fd,select.POLLIN)
    # Bypass any Python buffering just as a descriptor read would. The
    # caller retains ownership of the pipe and its EOF/close protocol.
    # A bounded, atomic stage has at most three positive returns and EOF.
    # Generic streaming producers can require additional short reads.
    buffers=[bytearray(demand(i)) for i in range(4)]
    with io.FileIO(fd,"rb",closefd=False) as raw:
        while True:
            index=len(samples)
            storage=buffers[index] if index<len(buffers) else bytearray(demand(index))
            if count_before_wait:
                count_start=time.monotonic_ns()
                # Keep the fixed-width kernel result. Decode occupancy only after
                # EOF, when formatting the evidence cannot delay the next read.
                queued=fcntl.ioctl(fd,termios.FIONREAD,_EMPTY_COUNT)
            select_start=time.monotonic_ns()
            ready=poller.poll(1000*max(0,deadline-time.monotonic()))
            if not ready:
                raise TimeoutError("private output read timed out")
            start=time.monotonic_ns()
            [(observed_fd,mask)]=ready
            if (observed_fd!=fd) | (mask==0) | ((mask & _READABLE_OR_CLOSED)!=mask):
                raise ValueError("unexpected output pipe readiness")
            used=raw.readinto(storage)
            end=time.monotonic_ns()
            if used is None:
                raise BlockingIOError(errno.EAGAIN,os.strerror(errno.EAGAIN))
            samples.append((mask,select_start,start,end,storage,used,count_start,queued))
            if used==0:
                break
            total+=used
            if total>1024:
                raise ValueError("private output exceeded decoder capacity")
    # Format and assemble private data after the final measured read. Between
    # probes we retain the returned bytes and the original clock samples.
    rows=[]
    parts=[]
    for mask,select_start,start,end,storage,used,count_start,queued in samples:
        part=memoryview(storage)[:used]
        row=dict(poll_mask=mask,select_start_ns=select_start,start_ns=start,end_ns=end,demand=len(storage),data=part.hex())
        if count_before_wait:
            row.update(count_start_ns=count_start,queued_before_wait=_PIPE_COUNT.unpack(queued)[0])
        rows.append(row)
        parts.append(part)
    report["private_output_reads"]=rows
    return b"".join(parts)


def collect(child,deadline,report,count_before_wait=False,reader=None):
    evidence={}
    answer=collect_stream(child.stdout if reader is None else reader,deadline,evidence,count_before_wait)
    tail,errors=child.communicate(timeout=max(0,deadline-time.monotonic()))
    if tail:
        raise ValueError("private output after EOF")
    report.update(evidence)
    return answer,errors


def check(rows,answer,origin,target):
    pos=0
    ends=[]
    full_demands=True
    returns=[]
    byte_upper=[]
    previous=origin
    if not isinstance(rows,list) or not 1<=len(rows)<=1025 or len(answer)>1024:
        raise ValueError("invalid bounded private read history")
    select_starts=[row.get("select_start_ns") for row in rows]
    has_select=any("select_start_ns" in row for row in rows)
    has_masks=any("poll_mask" in row for row in rows)
    first_closed_cursor=None
    last_open_cursor=-1
    has_counts=any("count_start_ns" in row or "queued_before_wait" in row for row in rows)
    written_counts=[]
    ready_on_entry=[]
    close_upper=None
    open_lower=None
    for i,row in enumerate(rows):
        start,end=row["start_ns"],row["end_ns"]
        part=bytes.fromhex(row["data"])
        if (type(start) is not int or type(end) is not int or not previous<=start<=end
                or (has_select and (type(select_starts[i]) is not int or not previous<=select_starts[i]<=start))
                or type(row["demand"]) is not int or row["demand"]!=demand(i)
                or len(part)>demand(i) or part!=answer[pos:pos+len(part)]
                or bool(part)!=(i+1<len(rows)) or (part and start<target)):
            raise ValueError("inconsistent private read prefix or clock")
        if has_counts:
            begin=row.get("count_start_ns")
            queued=row.get("queued_before_wait")
            if (not has_select or type(begin) is not int or not previous<=begin<=select_starts[i]
                    or type(queued) is not int or not 0<=queued<=len(answer)-pos
                    or (queued>0 and select_starts[i]<target)
                    or (written_counts and pos+queued<written_counts[-1])
                    or (close_upper is not None and pos+queued!=len(answer))):
                raise ValueError("inconsistent pre-wait pipe count")
            written_counts.append(pos+queued)
        if has_masks or has_counts:
            ready_on_entry.append(close_upper is not None or (has_counts and queued>0))
        if has_masks:
            mask=row.get("poll_mask")
            if (not has_select or type(mask) is not int
                    or mask not in (select.POLLIN,select.POLLHUP,select.POLLIN|select.POLLHUP)
                    or (not part and not mask & select.POLLHUP)):
                raise ValueError("inconsistent output pipe readiness")
            if mask & select.POLLHUP:
                if close_upper is None:
                    close_upper=start
                    first_closed_cursor=pos
            elif close_upper is not None:
                raise ValueError("writer reopened after final hangup")
            else:
                open_lower=select_starts[i]
                last_open_cursor=pos
        returns.append(end)
        if part:
            # Select certified at least the next byte. More bytes may have
            # arrived between selection and the ordinary read.
            byte_upper.append(start)
            byte_upper.extend([end]*(len(part)-1))
            full_demands &= len(part)==min(row["demand"],len(answer)-pos)
        pos+=len(part)
        previous=end
        if part:
            ends.append(pos)
    if pos!=len(answer):
        raise ValueError("missing private answer suffix")
    result=dict(cumulative_bytes=ends,read_start_ns=[r["start_ns"] for r in rows],
                read_return_ns=returns,eof_ns=previous,
                filled_positive_reads=full_demands,byte_publication_upper_ns=byte_upper,
                final_writer_close_upper_ns=rows[-1]["start_ns"])
    if has_masks:
        masks=[ready_mask(cursor,first_closed_cursor,len(answer)) for cursor in [0,*ends]]
        if masks!=[row["poll_mask"] for row in rows]:
            raise ValueError("inconsistent output pipe readiness")
        result["poll_masks"]=masks
        result["hangup_cursor_interval"]=[last_open_cursor+1,first_closed_cursor]
        result["last_open_lower_ns"]=open_lower
        result["final_writer_close_upper_ns"]=close_upper
        result["byte_publication_upper_ns"]=[min(t,close_upper) for t in byte_upper]
    if has_masks or has_counts:
        result["certified_ready_at_entry"]=ready_on_entry
    if has_counts:
        # bisect_right counts the samples excluding byte j. The next
        # sample, if present, already included that byte.
        upper=result["byte_publication_upper_ns"]
        lower=[]
        for j in range(len(answer)):
            before=bisect_right(written_counts,j)
            lower.append(rows[before-1]["count_start_ns"] if before else None)
            if before<len(rows):
                upper[j]=min(upper[j],select_starts[before])
        result.update(count_start_ns=[row["count_start_ns"] for row in rows],
                      queued_before_wait=[row["queued_before_wait"] for row in rows],
                      byte_publication_lower_ns=lower)
    if ends:
        result["publication_upper_ns"]=result["byte_publication_upper_ns"][0]
    if has_select:
        result["select_start_ns"]=select_starts
    return result


def receipt_cursor_windows(left, left_stamp, right, right_stamp, *, return_prefix=False):
    """Compare byte counts or the ordered sequence of read widths and EOF."""
    # Matching cumulative positions imply matching individual read widths
    # through that index. EOF is a separate, final zero-byte read.
    histories = [[*arm["cumulative_bytes"], None] for arm in (left, right)]
    common = 0
    for lpos, rpos in zip(*histories):
        if lpos != rpos:
            break
        common += 1

    arms = []
    cuts = {0}
    for role, (report, stamp) in enumerate(((left, left_stamp), (right, right_stamp))):
        starts = [t-stamp for t in report["read_start_ns"]]
        ends = [t-stamp for t in report["read_return_ns"]]
        if return_prefix:
            # Prefix lengths greater than common can only equal a prefix
            # from the same arm. Tuple labels preserve that distinction.
            positions = [(None if i <= common else role, i) for i in range(len(ends)+1)]
        else:
            starts, ends = starts[:-1], ends[:-1]
            positions = [0, *report["cumulative_bytes"]]
        arms.append((starts, ends, positions))
        cuts.update(t for t in starts + ends if t >= 0)

    certain, possible = [], []
    ticks = sorted(cuts)
    for t, end in zip(ticks, [*ticks[1:], None]):
        # Checked calls are serial. Only the first pending return can
        # straddle t, and its entire chunk contributes in one operation.
        lvals, rvals = [{pos[bisect_right(ends, t)], pos[bisect_right(starts, t)]}
                        for starts, ends, pos in arms]
        for differs, windows in ((lvals.isdisjoint(rvals), certain),
                                 (len(lvals | rvals) > 1, possible)):
            if differs:
                if windows and windows[-1][1] == t:
                    windows[-1][1] = end
                else:
                    windows.append([t, end])
    return dict(certain_ns=certain, possible_ns=possible)


def receipt_schedule_fit(left, left_stamp, right, right_stamp):
    """Fit one shift to checked read returns, including the final EOF."""
    if left["cumulative_bytes"] != right["cumulative_bytes"]:
        return {"matching_read_widths": False}
    bounds = []
    for begin, end, other_begin, other_end in zip(
            left["read_start_ns"], left["read_return_ns"],
            right["read_start_ns"], right["read_return_ns"]):
        bounds.append([begin-left_stamp-(other_end-right_stamp),
                       end-left_stamp-(other_begin-right_stamp)])
    return dict(matching_read_widths=True, genuine_minus_cover_brackets_ns=bounds, **constant_shift_fit(bounds))


def constant_shift_fit(bounds):
    """One integer offset for every supplied event bracket, across one or more runs."""
    lo = max(lower for lower, _ in bounds)
    hi = min(upper for _, upper in bounds)
    radius = max(0, (lo-hi+1)//2)
    return dict(minimum_max_error_without_shift_ns=max(0, lo, -hi),
                optimal_shift_range_ns=[lo-radius, hi+radius],
                minimum_max_error_with_shift_ns=radius)


def pipe_return_delays(reads, stage, *, frame_send_ends=None):
    """Bound each read's elapsed time since the kernel made that result available."""
    delays = []
    probes = []
    positive = len(reads["cumulative_bytes"])
    if len(reads["read_start_ns"]) != positive+1 or len(reads["read_return_ns"]) != positive+1:
        raise ValueError("missing terminal read bracket")
    for i, (begin, end) in enumerate(zip(reads["read_start_ns"], reads["read_return_ns"])):
        release = stage["publication_bracket_ns" if i < positive else "final_writer_close_bracket_ns"]
        if release is None or not (release[0] <= release[1] and begin <= end and release[0] <= end):
            raise ValueError("read cannot follow its pipe release")
        delays.append([max(0,begin-release[1]), end-release[0]])
        if "poll_masks" in reads:
            entry = reads["select_start_ns"][i]
            # Poll succeeded on this result before the post-poll clock sample.
            # Atomic publication supplies every positive read; final close
            # supplies EOF once the sole reader has drained the payload.
            if entry > begin or release[0] > begin:
                raise ValueError("pipe result unavailable by post-poll sample")
            width = begin-entry
            unavailable = [max(0,release[0]-entry), max(0,min(release[1],begin)-entry)]
            probe = dict(poll_envelope_ns=width, unavailable_ns=unavailable,
                         ready_ns=[width-unavailable[1],width-unavailable[0]],
                         read_envelope_ns=end-begin)
            if "target_ns" in stage:
                probe.update(entry_to_publication_target_ns=stage["target_ns"]-entry,
                             publication_target_to_poll_sample_ns=begin-stage["target_ns"])
            probes.append(probe)
    result = dict(cumulative_bytes=reads["cumulative_bytes"], delays_ns=delays)
    if probes:
        result["probes"] = probes
        first_close, last_close = stage["final_writer_close_bracket_ns"]
        polled = reads["read_start_ns"][-1]
        result["close_to_eof_poll_sample_ns"] = [max(0,polled-last_close), polled-first_close]
        if frame_send_ends is not None:
            receipt_send_end = frame_send_ends["receipt"]
            entry = reads["select_start_ns"][0]
            if receipt_send_end > entry:
                raise ValueError("first recipient poll precedes receipt forwarding completion")
            result["receipt_send_sample_to_entry_ns"] = entry-receipt_send_end
            result["frame_send_sample_to_publication_target_ns"] = {
                name:stage["target_ns"]-end for name,end in frame_send_ends.items()}
    return result


def paired_pipe_delays(left, right):
    match = left["cumulative_bytes"] == right["cumulative_bytes"]
    result = dict(matching_read_widths=match)
    if match:
        result["cumulative_bytes"] = left["cumulative_bytes"]
        result["genuine_minus_cover_return_delay_ns"] = [
            [a-d,b-c] for (a,b),(c,d) in zip(left["delays_ns"],right["delays_ns"])]
    else:
        # Positive reads may have no corresponding return in the other arm.
        # Both checked histories still end in one EOF read.
        a, b = left["delays_ns"][-1]
        c, d = right["delays_ns"][-1]
        result["genuine_minus_cover_eof_delay_ns"] = [a-d,b-c]
    if "close_to_eof_poll_sample_ns" in left and "close_to_eof_poll_sample_ns" in right:
        a, b = left["close_to_eof_poll_sample_ns"]
        c, d = right["close_to_eof_poll_sample_ns"]
        result["genuine_minus_cover_close_to_eof_poll_sample_ns"] = [a-d,b-c]
    if "probes" in left and "probes" in right:
        # At different widths only the two terminal EOF probes correspond.
        pairs = zip(left["probes"],right["probes"]) if match else [(left["probes"][-1],right["probes"][-1])]
        spans = []
        for a,b in pairs:
            row = {k:a[k]-b[k] for k in ("poll_envelope_ns","read_envelope_ns")}
            for k in ("entry_to_publication_target_ns","publication_target_to_poll_sample_ns"):
                if k in a and k in b:
                    row[k] = a[k]-b[k]
            for k in ("unavailable_ns","ready_ns"):
                row[k] = [a[k][0]-b[k][1],a[k][1]-b[k][0]]
            spans.append(row)
        result["genuine_minus_cover_probe_spans_ns"] = spans
    if "receipt_send_sample_to_entry_ns" in left and "receipt_send_sample_to_entry_ns" in right:
        result["genuine_minus_cover_receipt_send_sample_to_entry_ns"] = (
            left["receipt_send_sample_to_entry_ns"]-right["receipt_send_sample_to_entry_ns"])
        a = left["frame_send_sample_to_publication_target_ns"]
        b = right["frame_send_sample_to_publication_target_ns"]
        result["genuine_minus_cover_frame_send_sample_to_publication_target_ns"] = {
            name:a[name]-b[name] for name in a if name in b}
    return result


def stop_windows(left,right):
    """Union of half-open intervals where the returned payload prefixes differ."""
    if len(left)!=len(right) or left!=sorted(left) or right!=sorted(right):
        raise ValueError("expected matching ordered read milestones")
    return merge_windows(sorted((a,b)) for a,b in zip(left,right))


def merge_windows(intervals):
    """Union half-open disagreement intervals across observation channels."""
    windows=[]
    for lo,hi in sorted(intervals):
        if lo==hi:
            continue
        if windows and lo<=windows[-1][1]:
            windows[-1][1]=max(windows[-1][1],hi)
        else:
            windows.append([lo,hi])
    return windows

def publication_lead(upper,lower):
    """Offsets where at least one byte is certified present only on the first arm."""
    if len(upper)!=len(lower):
        raise ValueError("publication bounds need the same addressed byte stream")
    return merge_windows((a,b) for a,b in zip(upper,lower) if b is not None and a<b)


def bracket_windows(left,right):
    """Enclose kernel return cuts using the collector's disjoint read brackets."""
    times=sorted({t for arm in (left,right) for timeline in arm for t in timeline})
    certain,possible=[],[]
    for t,end in zip(times,times[1:]):
        (lmax,lmin),(rmax,rmin)=[[bisect_right(timeline,t) for timeline in arm] for arm in (left,right)]
        for keep,windows in ((lmax<rmin or rmax<lmin,certain),(lmax!=rmin or rmax!=lmin,possible)):
            if keep:
                if windows and windows[-1][1]==t:
                    windows[-1][1]=end
                else:
                    windows.append([t,end])
    return certain,possible
