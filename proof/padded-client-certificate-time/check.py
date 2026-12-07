"""Transfer the reference client's certificate date checks to the selected padded ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
REFERENCE = PROOF / "native-attestation-time/evidence.json"
RESTORE = PROOF / "padded-client-successor/restore.py"
LOADER = PROOF / "padded-cancellation-observer/machine.py"
SLICES = {
    "save_time_and_call_profile": (0x389908, 0x38992C),
    "first_ca": (0x3899B0, 0x3899E4),
    "intermediate_ca": (0x389C40, 0x389CCC),
    "leaf": (0x389AD8, 0x389B34),
    "time_rejection": (0x389D40, 0x389D5C),
}
FUNCTION = "confined_boundary::attestation_path::verify::<confined_nitro::verify::NativeVerifier>"
CALLS = {0x389928: "confined_boundary::attestation_path::profile", 0x389C94: "memcpy"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def symbols(path):
    selected = {}
    for line in subprocess.check_output(["nm", "-nSC", path], text=True).splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) == 4 and fields[3] in {FUNCTION, *CALLS.values()}:
            if fields[3] in selected:
                raise ValueError("ambiguous function " + fields[3])
            selected[fields[3]] = (int(fields[0], 16), int(fields[1], 16))
    return selected


def body(data, base, size):
    segments = runpy.run_path(str(LOADER))["loads"](data)
    [matched] = [segment[base-start:base-start+size] for start,(flags,segment,_) in segments
                 if flags & 1 and start <= base and base+size <= start+len(segment)]
    return matched


def call_target(word, pc):
    if word >> 26 != 0b100101:
        raise ValueError("missing direct call")
    imm = word & 0x3ffffff
    return pc + 4 * (imm - (1 << 26) if imm & (1 << 25) else imm)


def compare(stock, padded, old_symbols, new_symbols):
    old_pc = old_symbols[FUNCTION][0]
    new_pc = new_symbols[FUNCTION][0]
    for begin, end in SLICES.values():
        for pc in range(begin, end, 4):
            off = pc - old_pc
            a = struct.unpack_from("<I", stock, off)[0]
            b = struct.unpack_from("<I", padded, off)[0]
            if pc in CALLS:
                target = CALLS[pc]
                if call_target(a,pc) != old_symbols[target][0] or call_target(b,new_pc+off) != new_symbols[target][0]:
                    raise ValueError("different callee at " + hex(pc))
            elif a != b:
                raise ValueError("different instruction at " + hex(pc))
            elif a & 0x1f000000 == 0x10000000 or a & 0x3b000000 == 0x18000000 or a >> 26 == 0b100101:
                raise ValueError("unaccounted PC-relative data or call at " + hex(pc))


def check(old_path, new_path):
    receipt = json.loads(REFERENCE.read_bytes())
    old, new = old_path.read_bytes(), new_path.read_bytes()
    runpy.run_path(str(RESTORE))["check_client"](new)
    if digest(old) != receipt["client_sha256"]:
        raise ValueError("different stock client")
    revision = "f0fe9c54c4a17f129c64a6041d7dc94121e667c4"
    if digest(REFERENCE.read_bytes()) != "ff793dabf2609da03c93b49794d98e500e63e2308b3724d5ee03f10091a90067":
        raise ValueError("different reference article")
    for name, pin in receipt["inputs_sha256"].items():
        if digest(subprocess.check_output(["git","-C",PROOF.parent,"show",revision+":"+name])) != pin:
            raise ValueError(name)
    osy, nsy = symbols(old_path), symbols(new_path)
    linked = receipt["linked"]["path_verify"]
    base, size = osy[FUNCTION]
    if (base,size) != (int(linked["pc"],16),linked["bytes"]) or nsy[FUNCTION][1] != size:
        raise ValueError("different certificate path layout")
    a, b = body(old,*osy[FUNCTION]), body(new,*nsy[FUNCTION])
    if digest(a) != linked["sha256"]:
        raise ValueError("different proved reference instructions")
    compare(a,b,osy,nsy)
    controls = {"first_ca_lower_bound":0x3899d8, "leaf_upper_bound":0x389b30, "intermediate_copy_target":0x389c94}
    for label, pc in controls.items():
        mutation = bytearray(b)
        mutation[pc-base] ^= 1
        try:
            compare(a,mutation,osy,nsy)
        except ValueError:
            continue
        raise ValueError("missed control " + label)
    return {"reference_elf":digest(old),"selected_elf":digest(new),"reference_receipt":digest(REFERENCE.read_bytes()),
            "selected_slices":{k:{"pc":hex(nsy[FUNCTION][0]+lo-base),"bytes":hi-lo} for k,(lo,hi) in SLICES.items()},
            "selected_callees":{k:hex(nsy[k][0]) for k in CALLS.values()},"rejected_changes":list(controls),
            "inputs_sha256":{str(p.relative_to(PROOF.parent)):digest(p.read_bytes()) for p in [Path(__file__).resolve(),REFERENCE,RESTORE,LOADER]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("padded",type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock,args.padded),indent=2,sort_keys=True))
