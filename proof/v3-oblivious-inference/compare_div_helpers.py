"""Transport ordinary-route helper checks to the integer-divider service."""
import argparse
import hashlib
from pathlib import Path
import re

from check_service_div import SERVICE
from check_stack_wipe import MEMSET, SERVICE as PREVIOUS, memset_body
from compare_stack_wipe import canonical, disassemble, relocations, rodata, symbols


def helpers(path):
    names, slots = symbols(path), relocations(path)
    base, data = rodata(path)
    entry, = [pc for pc, symbol in names.items() if symbol == "memset"]
    if hashlib.sha256(memset_body(path, entry)).hexdigest() != MEMSET:
        raise ValueError("different linked memset implementation")
    result = {}
    for suffix, kind, through_return in (
            ("7decoder6matvec", "t", True), ("9embedding4scan", "T", True),
            ("12native_float3exp", "T", False), ("4sqrt5sqrtf", "T", False),
            ("7v3_wire12encode_reply", "T", False), ("7v3_wire14decode_request", "T", False)):
        start, end, code = disassemble(path, suffix, kind_expected=kind)
        if through_return:
            # Only the trailing failure blocks are excluded. The branch
            # targets leading to them still have to match at each guard.
            ret, = [pc for pc, (_, asm) in code.items() if asm == "ret"]
        view = []
        for pc, (nxt, asm) in code.items():
            if through_return and pc > ret:
                break
            op, args = canonical(asm, start, end, names, slots)
            if "slot " in args:
                if not re.fullmatch(r"\*slot [0-9a-f]+ -> memset", args) or op != "call":
                    raise ValueError("unclassified relocation " + asm)
                args = "*slot -> memset"
            address = re.search(r"data ([0-9a-f]+)", args)
            if address:
                if op not in {"movss", "ucomiss", "mulss", "addss", "subss", "andps", "xorps"}:
                    raise ValueError("unclassified RIP load " + asm)
                size = 16 if op.endswith("ps") else 4
                offset = int(address[1], 16) - base
                if not 0 <= offset <= len(data)-size:
                    raise ValueError("constant outside read-only section")
                args = args.replace(address[0], "constant " + data[offset:offset+size].hex())
            view.append((pc-start, nxt-pc, op, args))
        result[suffix.strip()] = view
    return result


def check(old, new):
    for path, digest in ((old, PREVIOUS), (new, SERVICE)):
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("unexpected service image")
    before, after = helpers(old), helpers(new)
    for name, view in before.items():
        if after[name] != view:
            raise ValueError("different helper body " + name)
        print(name, len(view), "matching instruction sites")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous", type=Path)
    cli.add_argument("service", type=Path)
    args = cli.parse_args()
    check(args.previous, args.service)
