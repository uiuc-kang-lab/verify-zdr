"""Bind a completed genuine client's output cursor to the common-refusal native costs."""
import re


DATA_WRITE_COSTS = (62, 64, 66, 93)


def check(rows, ready, size):
    if not 0 <= size <= 256 or len(rows)<2:
        raise ValueError("invalid genuine writer extent or trace")
    dup = [i for i,line in enumerate(rows) if re.match(r"fcntl\((?:1|0x1),",line)]
    write = re.compile(r"write\((0x[0-9a-f]+|0), (0x[0-9a-f]+), (0x[0-9a-f]+|0)\)\s+= (0x[0-9a-f]+|0)")
    outputs = [i for i,line in enumerate(rows) if line.startswith(("write(", "writev("))]
    if not ready:
        diagnostic = write.fullmatch(rows[-2]) if len(rows)>=2 else None
        if (size or dup or outputs != [len(rows)-2] or diagnostic is None
                or [int(diagnostic[k],0) for k in (1,3,4)] != [2,29,29]
                or re.fullmatch(r"exit_group\(1\)\s+= \?",rows[-1]) is None):
            raise ValueError("different genuine refused output trace")
        return dict(stdout_duplicated=False, stderr_bytes=29)
    if len(dup)!=1 or any(i<dup[0] for i in outputs):
        raise ValueError("expected one genuine stdout duplication before output")
    opened = re.fullmatch(r"fcntl\(1, F_DUPFD_CLOEXEC, 3\)\s+= (\d+)",rows[dup[0]])
    if opened is None or int(opened[1])<3:
        raise ValueError("missing successful genuine stdout duplication")
    fd = int(opened[1])
    if (re.fullmatch(rf"close\({fd}\)\s+= 0",rows[-2]) is None
            or re.fullmatch(r"exit_group\(0\)\s+= \?",rows[-1]) is None):
        raise ValueError("incomplete genuine writer close or exit")
    sent, base = 0, None
    chunks = []
    for row in rows[dup[0]+1:-2]:
        match = write.fullmatch(row)
        if match is None:
            raise ValueError("expected ordinary completed genuine write")
        descriptor, pointer, demand, count = (int(group,0) for group in match.groups())
        if base is None:
            base = pointer
        if (descriptor != fd or not base or base + size > 1 << 64 or pointer != base+sent or demand != size-sent
                or not 0<count<=demand):
            raise ValueError("different genuine write cursor")
        sent += count
        chunks.append(count)
    if sent != size:
        raise ValueError("incomplete genuine output")
    calls = len(chunks)
    direct = 36+12*calls if calls else 32
    return dict(stdout_duplicated=True, write_returns=chunks, direct_instructions=direct,
                including_data_write_callees=[direct + min(DATA_WRITE_COSTS)*calls, direct + max(DATA_WRITE_COSTS)*calls])
