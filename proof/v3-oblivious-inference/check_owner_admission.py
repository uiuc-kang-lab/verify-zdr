"""Check the enrolled x86 classifier and its fixed input and stack accesses."""
import argparse
import hashlib
from pathlib import Path
import re

from candidate_owner_handoff import ADMISSION_BYTES, ADMISSION_SHA256
from check_cache import instructions


def check(binary):
    data = binary.read_bytes()
    if len(data) != ADMISSION_BYTES or hashlib.sha256(data).hexdigest() != ADMISSION_SHA256:
        raise ValueError("different owner admission executable")
    code = instructions(binary, "15owner_admission8admitted", "t")
    rows = [asm for _, asm in code.values()]
    jumps = [(i, row) for i, row in enumerate(rows) if row.startswith(("j", "call", "ret"))]
    (tail, branch), (last, ret) = jumps
    if not branch.startswith("jne ") or last != len(rows)-1 or ret != "ret":
        raise ValueError("unexpected classifier control flow")
    head = list(code).index(int(branch.split()[1], 16))
    if (rows[tail-2:tail] != ["dec %rdx", "cmp $0xffffffffffffffc0,%rdx"]
            or rows[:head].count("xor %edx,%edx") != 1):
        raise ValueError("different classifier iteration count")
    input_loads = []
    for i, row in enumerate(rows):
        if i > rows.index("xor %edx,%edx") and i < tail-2 and re.search(r"(?:^|[, ])%(rdx|edx|dx|dl|dh)$",row):
            raise ValueError("changed loop counter")
        if head <= i < tail and (row.startswith(("push","pop")) or row.endswith(",%rsp")):
            raise ValueError("changed loop stack base")
        if row.startswith("lea ") or "nop" in row:
            continue
        for base in re.findall(r"\(([^)]*)\)", row):
            if base == "%rdi" and i < head:
                input_loads.append(row)
            elif base != "%rsp" and not (base == "%rsp,%rdx,1" and head <= i < tail):
                raise ValueError("different classifier data address")
    expected = [f"movups {offset:#x}(%rdi),%xmm{i}" for i,offset in enumerate((1,17,33,49))]
    if input_loads != expected + ["movzbl (%rdi),%ecx"]:
        raise ValueError("different input loads")
    return len(rows) + 63*(tail-head+1)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    print(f"{check(cli.parse_args().binary)} classifier instructions per complete record")
