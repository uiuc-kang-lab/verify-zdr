"""Certify the linked static client's single-threaded read before checkpoint thread creation."""
import argparse
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

from check_genuine_frame import DIRECT_CLIENT
from check_recipient_completion_order import Routine, output, require

FLAG = 0xeb4a58
# All external code references to these functions, including references via
# relocation cells. An empty class of initializers/task creators cannot be
# inferred from symbol names alone: scan all decoded executable sections.
CALLERS = {
    0xe20b30: {0xd6baaf},                              # __libc_early_init
    0xdb3f30: {0xd44222},                              # pthread_create
    0xd44140: {0xa73461,0xa737e1,0xa73b6f},            # Thread::new
    0xa73230: {0xa78190}, 0xa735b0: {0xa78977}, 0xa73930: {0xa7f07d},
    0xa7ef80: {0xa781df,0xa789bb},                      # notifier constructor
    0xa78090: {0xa7156d}, 0xa71440: {0xa7193f}, 0xa716d0: {0xa7917f},
    0xa78870: {0xa7f875}, 0xa7f730: {0xa7fc93},
    0xa7f9c0: {0xa7964b},                              # genuine checkpoint
    0xa78d60: {0xa7a145},                              # cover request
    0xa79270: {0xa7a02d},                              # genuine request
}


def audit(path):
    syms = output("nm","-nS",path)
    sizes = {int(pc,16):int(n,16) for pc,n in re.findall(r"^(\w+) (\w+) [Tt] ",syms,re.M)}
    names = output("nm","-nC",path)
    for pc,name in [(0xdb3f30,"pthread_create"),(0xd44140,"<std::sys::thread::unix::Thread>::new"),
                    (FLAG,"__libc_single_threaded"),(0xe20b30,"__libc_early_init"),
                    (0xa79270,"nitro_framed_client::genuine_request")]:
        require(re.search(rf"^0*{pc:x} [A-Za-z] {re.escape(name)}$",names,re.M),"different client symbols")
    dyn = output("readelf","-Wd",path)
    require("(NEEDED)" not in dyn and "INTERP" not in output("readelf","-Wl",path)
            and "contains 1 entry:" in output("readelf","--dyn-syms","-W",path),
            "different static client linkage")
    data = path.read_bytes()
    sh = re.search(r"^\s*\d+ \.data\s+\w+\s+(\w+)\s+\w+\s+(\w+)\s+",output("objdump","-h",path),re.M)
    require(data[FLAG-int(sh[1],16)+int(sh[2],16)]==1,"different initial flag")
    starts = sorted(CALLERS)
    def target(x):
        i = bisect_right(starts,x)-1
        if i>=0 and x<starts[i]+sizes[starts[i]]:
            return starts[i]
        return None

    slots = {}
    relocs = output("readelf","-Wr",path)
    for slot,kind,value in re.findall(r"^(\w+)\s+\w+ R_X86_64_(I?RELATIVE)\s+(\w+)$",relocs,re.M):
        x = int(value,16)
        dest = target(x)
        require(x!=FLAG, "flag address escapes through a relocation")
        if dest is not None:
            require(kind=="RELATIVE" and x==dest,"unexpected relocation into creation/initialization code")
            slots[int(slot,16)]=dest
    require(slots=={0xeac5c8:0xdb3f30,0xeab960:0xd44140},"different creation slots")
    refs, stores = defaultdict(set), {}
    exact = {}
    row = re.compile(r"^\s*([0-9a-f]+):\s+(.+)$")
    address = re.compile(r"(?:# |\b(?:j\w+|call)\s+)(?:0x)?([a-f0-9]+) <")
    for line in output("objdump","-dw","--no-show-raw-insn",path).splitlines():
        match = row.match(line)
        if not match:
            continue
        pc = int(match[1],16)
        ins = " ".join(match[2].split())
        if pc in (0xd6baaa,0xe20b43):
            exact[pc] = ins
        reference = address.search(ins)
        if not reference:
            continue
        x = int(reference[1],16)
        if x==FLAG:
            if not (ins.startswith("cmpb $0x0,") or re.match(r"movzbl [^,]+\(%rip\),%\w+ ",ins)):
                stores[pc] = ins.split(" #")[0]
            continue
        dest = slots.get(x) or target(x)
        if dest is None or dest<=pc<dest+sizes[dest]:
            continue
        require((x==dest or x in slots) and
                re.match(r"(?:addr32 )?call ",ins), f"other external entry to {dest:#x} at {pc:#x}")
        refs[dest].add(pc)
    require(dict(refs)==CALLERS,"different linked thread-creation or initialization paths")
    require(stores=={0xe20b52:"mov %bl,0x93f00(%rip)",0xdb44f9:"movb $0x0,0x100558(%rip)"},
            "different flag access")
    require(exact.get(0xd6baaa)=="mov $0x1,%edi" and exact.get(0xe20b43)=="mov %edi,%ebx",
            "initializer no longer sets the single-thread flag")
    main = Routine(path,0xa79a40,sizes[0xa79a40])
    request = Routine(path,0xa79270,sizes[0xa79270])
    require(not main.reaches(0xa7a145,0xa7a02d) and not main.reaches(0xa7a02d,0xa7a145),
            "cover and genuine paths can execute together")
    require(request.reaches(request.entry,0xa79388) and request.reaches(0xa79388,0xa7964b)
            and not request.reaches(request.entry,0xa7964b,0xa79388)
            and not request.reaches(0xa7964b,0xa79388),"genuine threads can precede stdin")
    return "Single"


def check(path):
    require(sha256(path.read_bytes()).hexdigest()==DIRECT_CLIENT,"different client ELF")
    mode = audit(path)
    with TemporaryDirectory() as tmp:
        changed = Path(tmp)/"client"
        raw = path.read_bytes()
        # Check the semantic guard even after bypassing the whole-file pin.
        old = bytes.fromhex("bf01000000e87c500b00")
        require(raw.count(old)==1,"different initial state mutation site")
        call = bytes.fromhex("488d742414e8a3e7ffff")
        require(raw.count(call)==1,"different pre-read call mutation site")
        # Call the genuine worker's thread constructor in place of read_preloaded.
        altered_call = call[:6]+struct.pack("<i",0xa735b0-0xa7938d)
        for before,after,reason in [
            (old,bytes.fromhex("bf00000000")+old[5:],"initializer"),
            (call,altered_call,"creation or initialization paths"),
        ]:
            changed.write_bytes(raw.replace(before,after))
            try:
                audit(changed)
            except ValueError as exc:
                require(reason in str(exc),"negative control failed at an unrelated check")
            else:
                raise ValueError("accepted different pre-read thread state")
    return mode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    print(check(parser.parse_args().client))
