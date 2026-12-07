"""Check the write cursor after one complete addressed-decoder input read."""
import re

DECODER_COST = 46_107_066
FULL_WRITE_SUFFIX = 21
SHORT_WRITE_COST = 14
INTERRUPTED_WRITE_COST = 7


def check(rows, length, status, *, gated=False, balanced=False):
    if balanced and not gated:
        raise ValueError("balanced writer requires a receipt gate")
    if not 0 <= length <= 256 or status not in (0, 65) or (status == 65 and length):
        raise ValueError("different addressed decoder outcome")
    transfers = [i for i, row in enumerate(rows) if row.startswith(("read(0,", "write(", "writev("))]
    if len(transfers) < 2:
        raise ValueError("missing addressed input or output transfer")
    first = transfers[0]
    frame_bytes = 17 if gated else 16
    if not re.fullmatch(rf"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= {frame_bytes:#x}", rows[first]):
        raise ValueError("expected one complete addressed input read")
    if not re.fullmatch(rf"exit_group\({status}\)\s+= \?", rows[-1]):
        raise ValueError("different addressed decoder exit")
    sent, base, interrupted, shorts = 0, None, 0, 0
    done = False
    write = re.compile(r"write\(0x1, (0x[0-9a-f]+), (0x[0-9a-f]+|0)\)\s+= (0x[0-9a-f]+|0|-1 EINTR \([^)]*\))")
    for row in rows[first+1:-1]:
        match = write.fullmatch(row)
        if done or match is None:
            raise ValueError("unexpected syscall in addressed write loop")
        address, demand, result = match.groups()
        pointer = int(address, 16)
        if base is None:
            base = pointer
        if not base or base + length > 1 << 64 or pointer != base + sent or int(demand, 0) != length - sent:
            raise ValueError("different addressed write cursor")
        if result.startswith("-1 EINTR"):
            interrupted += 1
            continue
        count = int(result, 0)
        done = count == length - sent
        if not done and not 0 < count < length - sent:
            raise ValueError("invalid addressed partial write")
        shorts += int(not done)
        sent += count
    if not done:
        raise ValueError("missing completed addressed write")
    suffix = (27 + 5*interrupted + 16*shorts if balanced else
              FULL_WRITE_SUFFIX + INTERRUPTED_WRITE_COST * interrupted + SHORT_WRITE_COST * shorts)
    result = dict(output_bytes=sent, interrupted=interrupted, short_writes=shorts,
                decoder_return_through_exit=suffix, decoder_entry_through_exit=DECODER_COST + suffix)
    if gated:
        result["gate_entry_through_exit"] = 19 + 23 + DECODER_COST + suffix
    return result
