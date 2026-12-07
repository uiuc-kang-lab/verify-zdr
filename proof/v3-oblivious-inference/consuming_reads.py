"""Invert ordered nonblocking read brackets on a one-record recipient pipe."""


def read_bounds(answer, calls, anchor, horizon, *, all_instants=False):
    # Inclusive bounds in the observer clock. Keep the write-before-close
    # constraint on the resulting rectangle.
    ws, we = anchor+1_000_000_000, horizon
    cs, ce = anchor+1_100_000_000, horizon
    cursor, previous = 0, anchor
    for demand, returned, start, end in calls:
        if (any(type(v) is not int for v in (demand,start,end))
                or demand < 0 or not previous <= start <= end <= horizon):
            raise ValueError("invalid read extent or clock bracket")
        previous = end
        prefix = answer[cursor:cursor+demand]
        open_read = prefix.hex() if prefix or not demand else None
        states = [k for k,value in enumerate((
            None if demand else "", open_read, prefix.hex()
        )) if value == returned]
        if not states:
            raise ValueError("read differs from the protected record or pipe state")
        # For a forced reply even the earliest instant must have reached
        # its first allowed phase, and the latest must not pass the last.
        reached_by, absent_through = (start,end) if all_instants else (end,start)
        if states[-1] == 0:
            ws = max(ws,absent_through+1)
        if states[0] >= 1:
            we = min(we,reached_by)
        if states[-1] < 2:
            cs = max(cs,absent_through+1)
        if states[0] == 2:
            ce = min(ce,reached_by)
        if returned is not None:
            cursor += len(bytes.fromhex(returned))
    if ws > we or cs > ce or ws >= ce:
        return None
    return dict(consumed_bytes=cursor, write_ns=[ws-anchor,we-anchor], close_ns=[cs-anchor,ce-anchor])


def fitting_reads(answer, calls, anchor, horizon):
    fit = read_bounds(answer, calls, anchor, horizon)
    if fit is None:
        raise ValueError("no ordered publication times explain the reads")
    return fit


def check_reads(report):
    s = report["staged_output"]
    record = report["answer"].encode()
    calls = report["recipient_reads"]["calls"]
    partial = report["recipient_reads"]["partial"]
    if (len(calls) != 5 or any(not isinstance(row,list) or len(row)!=4 for row in calls)
            or [row[:2] for row in calls] != [
                [1,None],[2,record[:2].hex()],[256,record[2:].hex()],[1,None],[1,""]]
            or len(record)<=2 or "target_randomness" in report or report.get("target_anchor")!="public_client_eof_return"
            or len(partial)!=3 or any(type(x) is not int for x in partial)
            or partial[:2]!=[len(record)-2,1]):
        raise ValueError("unexpected staged recipient read history")
    fit = fitting_reads(record,calls,s["armed_ns"],calls[-1][3])
    ws,we = (x-s["armed_ns"] for x in s["write_ns"])
    cs,ce = (x-s["armed_ns"] for x in s["close_ns"])
    if (not s["before"][2]<=calls[0][2]<=calls[0][3]<=s["write_ns"][0]
            or not s["after"][2]<=calls[1][2]<=calls[1][3]<=partial[2]<=calls[2][2]
            or calls[3][3]>s["close_ns"][0] or s["final"][2]>calls[4][2]
            or not fit["write_ns"][0]<=ws<=we<=fit["write_ns"][1]
            or not fit["close_ns"][0]<=cs<=ce<=fit["close_ns"][1]):
        raise ValueError("staged write or close inconsistent with consuming probes")
    return fit
