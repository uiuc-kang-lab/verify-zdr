"""Count instructions retired in the enrolled protected acquisition's two successful Process::wait calls."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_recipient_completion_order import Routine, output, require

PIN = "f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b"
BLOCKING = "89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62"
ENTRY = 0x1a1de0
HEAD = 0x1a1e40


def trace(routine, start, end, choices):
    """Retain call instructions and follow their normal return continuations."""
    pc = start
    path = []
    used = set()
    while True:
        require(pc not in path, "unexpected cycle")
        path.append(pc)
        op, args = routine.code[pc]
        edges = routine.edges[pc]
        if pc in choices:
            expected, target, taken = choices[pc]
            require(op == expected and int(args.split()[0], 16) == target and len(edges) == 2,
                    "unexpected branch at " + hex(pc))
            used.add(pc)
            pc = target if taken else next(iter(edges - {target}))
        elif op == "ret":
            require(end is None, "early return")
            break
        else:
            require(len(edges) == 1, "unclassified control flow at " + hex(pc))
            pc, = edges
        if pc == end:
            break
    require(used == choices.keys(), "unused branch assumption")
    return path


def check_body(image):
    symbols = {name: (int(pc, 16), int(size, 16)) for pc, size, name in re.findall(
        r"^(\w+) (\w+) [tT] (.*)$", output("nm", "-nSC", image), re.M)}
    routine = Routine(image, *symbols["<v3_recipient_origin::pipeline::Process>::wait"])
    require(routine.entry == ENTRY, "different wait entry")
    wait = symbols["<std::process::Child>::try_wait"][0]
    sleep = symbols["std::thread::functions::sleep"][0]
    rel = output("readelf", "-Wr", image)
    for slot, target in [(0x5377e8, wait), (0x537828, sleep)]:
        require(re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_RELATIVE\s+{target:x}$", rel, re.M),
                "different wait/sleep relocation")
    require(re.search(r"^0*537820\s+\w+ R_X86_64_GLOB_DAT\s+\w+ clock_gettime@GLIBC_2.17 ", rel, re.M),
            "different clock relocation")
    for pc, op, arg in [
        (0x1a1dfc, "call", "*0x3959e6(%rip)"), (0x1a1e02,"cmpb","$0x0,(%rsp)"),
        (0x1a1e1e,"mov","0x3959fb(%rip),%rbp"), (0x1a1e25,"mov","0x3959fc(%rip),%rbx"),
        (0x1a1e2c,"mov","0x3959b5(%rip),%r13"), (HEAD,"cmpl","$0x1,0x4(%rsp)"),
        (0x1a1e52,"mov","$0x1,%edi"), (0x1a1e5a,"call","*%rbp"), (0x1a1e5c,"test","%eax,%eax"),
        (0x1a1e64,"imul","$0xffffffffc4653600,(%rsp),%rax"), (0x1a1e6c,"mov","%r14,%rcx"),
        (0x1a1e6f,"sub","0x8(%rsp),%rcx"), (0x1a1e74,"add","%rax,%rcx"),
        (0x1a1e77,"test","%rcx,%rcx"), (0x1a1ec5,"mov","$0x4c4b40,%eax"),
        (0x1a1ed6,"call","*%rbx"), (0x1a1ede,"call","*%r13"), (0x1a1ee1,"cmpb","$0x0,(%rsp)"),
    ]:
        routine.instruction(pc - ENTRY, op, arg)
    # Initial try_wait returned Ok. The head inspects its Option. For each
    # pending observation the clock succeeds, time remains, and try_wait
    # returns Ok again. A later Some(status) takes the successful return.
    entry = trace(routine, ENTRY, HEAD, {0x1a1e06: ("je", 0x1a1e1b, True)})
    ready = trace(routine, HEAD, None, {0x1a1e45: ("je", 0x1a1ef0, True)})
    pending = trace(routine, HEAD, HEAD, {
        0x1a1e45: ("je", 0x1a1ef0, False), 0x1a1e5e: ("jne", 0x1a1f00, False),
        0x1a1e7a: ("jle", 0x1a1f29, False), 0x1a1ee5: ("je", HEAD, True)})
    direct = lambda path: Counter(pc for pc in path if routine.code[pc][0] == "call")
    require(direct(entry + ready) == {0x1a1dfc: 1} and
            direct(pending) == {0x1a1e5a: 1, 0x1a1ed6: 1, 0x1a1ede: 1}, "unexpected callees")
    require((len(entry),len(ready),len(pending)) == (19,16,42), "different retired counts")
    caller = Routine(image, *symbols["v3_recipient_origin::pipeline::acquire"])
    sites = [pc for pc, (op, args) in caller.code.items()
             if op == "call" and args.split()[0] == f"{ENTRY:x}"]
    require(sites == [0x1a3d5a, 0x1a3dc6], "different acquisition wait sites")
    for address, op, operand in [
        (0x1a3d52,"lea","0x38(%rsp),%rsi"), (0x1a3d57,"mov","%r12,%rdx"),
        (0x1a3d5f,"cmpl","$0x1,0x2b0(%rsp)"), (0x1a3d67,"je","1a3cd9 "),
        (0x1a3d6d,"cmpl","$0x0,0x2b4(%rsp)"), (0x1a3d75,"je","1a3db6 "),
        (0x1a3dbe,"lea","0x7c(%rsp),%rsi"), (0x1a3dc3,"mov","%r12,%rdx"),
        (0x1a3dcb,"cmpl","$0x1,0x2b0(%rsp)"), (0x1a3dd3,"je","1a3cd9 "),
    ]:
        caller.instruction(address - caller.entry, op, operand)
    return len(entry) + len(ready), len(pending)


def blocking_body(image):
    rel = output("readelf", "-Wr", image)
    for slot, symbol in [(0x5385f0,"syscall@GLIBC_2.2.5"), (0x538670,"clock_gettime@GLIBC_2.17"),
                         (0x538678,"ppoll@GLIBC_2.4"), (0x538540,"__errno_location@GLIBC_2.2.5")]:
        require(re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_GLOB_DAT\s+\w+ {re.escape(symbol)} ", rel, re.M),
                "different platform callee " + symbol)
    symbols = {name: (int(pc,16), int(size,16)) for pc,size,name in re.findall(
        r"^(\w+) (\w+) [tT] (.*)$",output("nm","-nSC",image),re.M)}
    child_wait = symbols["<std::process::Child>::wait"][0]
    require(re.search(rf"^0*538608\s+\w+ R_X86_64_RELATIVE\s+{child_wait:x}$", rel, re.M),
            "different final process wait")
    def routine(name):
        return Routine(image,*symbols[name])
    def instructions(name):
        addr, size = symbols[name]
        listing = output("objdump", "-dw", "--no-show-raw-insn", f"--start-address={addr}",
                         f"--stop-address={addr+size}", image)
        return {int(pc,16): (op,args.strip()) for pc,op,args in re.findall(
            r"^\s*([0-9a-f]+):\s+(\S+)[ \t]*(.*)$",listing,re.M)}

    constructor = instructions("<v3_recipient_origin::pipeline::Process>::new")
    # Valid pidfd_open return is a nonnegative c_int. Its straight-line
    # continuation copies the owned child and saves the pidfd before return.
    created = {pc:item for pc,item in constructor.items() if pc <= 0x1a23e4}
    require([op for op,_ in created.values()] == [
        "push","push","push","mov","mov","mov","mov","xor","xor","call","test","js","cmp","je",
        "movups","movups","movups","movups","mov","pop","pop","pop","ret"], "different constructor path")
    for pc,operand in [(0x1a23ab,"0x8(%rsi),%esi"),(0x1a23ae,"$0x1b2,%edi"),
                       (0x1a23b3,"%edx,%edx"),(0x1a23b7,"*0x396233(%rip)"),
                       (0x1a23c0,"1a23e5 "),(0x1a23c5,"1a246b "),(0x1a23db,"%eax,0x1c(%r14)")]:
        require(created[pc][1].startswith(operand), "different pidfd constructor operand")

    # The last successful instruction is an indirect tail transfer outside
    # the function. Parse its exact basic blocks separately from Routine,
    # which accepts only direct jumps within a checked function.
    wrapper = instructions("<v3_recipient_origin::pipeline::Process>::wait")
    success = [insn for pc,insn in wrapper.items() if pc <= 0x1a2538 or pc >= 0x1a254c]
    require([op for op,_ in success] == ["push","push","push","mov","mov","mov","mov","call","test","je",
                                         "mov","mov","add","pop","pop","jmp"]
            and success[5][1]=="0x1c(%rsi),%edi" and success[7][1].startswith("1a2df0 ")
            and success[9][1].startswith("1a254c ") and success[-1][1].startswith("*0x3960a9(%rip)")
            and "# 538608 " in success[-1][1], "different wait wrapper")
    poll = routine("v3_recipient_origin::pipeline::wait_readable")
    head = 0x1a2e80
    for pc,op,args in [(0x1a2e05,"movl","$0x1,0x14(%rsp)"),(0x1a2e17,"mov","$0x1,%edi"),
                       (0x1a2e1c,"call","*0x39584e(%rip)"),(0x1a2e63,"mov","0x39580e(%rip),%rbp"),
                       (0x1a2e8f,"cmp","%r14,%rbx"),(0x1a2ea8,"cmovo","%rax,%rcx"),
                       (0x1a2eac,"test","%rcx,%rcx"),(0x1a2eda,"mov","$0x1,%esi"),
                       (0x1a2ee7,"xor","%ecx,%ecx"),(0x1a2ee9,"call","*%rbp"),(0x1a2eef,"cmp","$0x1,%eax"),
                       (0x1a2f62,"and","$0xffffffef,%eax"),(0x1a2f65,"cmp","$0x1,%ax"),
                       (0x1a2f18,"cmp","$0x23,%al"),(0x1a2f1c,"cmp","%r14,%rbx"),
                       (0x1a2f28,"mov","$0x1,%edi"),(0x1a2f30,"call","*0x39573a(%rip)")]:
        poll.instruction(pc-poll.entry,op,args)
    prefix = trace(poll,poll.entry,head,{0x1a2e24:("je",0x1a2e60,True)})
    def attempt(positive,readable):
        return {0x1a2eaf:("jg",0x1a2eb3,positive),0x1a2eed:("je",0x1a2f4e,False),
                0x1a2ef2:("je",0x1a2f5d,readable)}
    for positive,n in [(True,64),(False,65)]:
        path = trace(poll,head,None,{**attempt(positive,True),0x1a2f69:("jne",0x1a2f82,False)})
        require(len(prefix)+len(path)==n and [pc for pc in prefix+path if poll.code[pc][0]=="call"]
                == [0x1a2e1c,0x1a2ee9], "unexpected ready-path count or callees")
    for alternate,n in [(False,49),(True,52)]:
        path = trace(poll,head,head,{**attempt(True,False),0x1a2f0a:("jne",0x1a2f43,alternate),
            0x1a2f1a:("jne",0x1a2f72,False),0x1a2f1f:("jle",0x1a2f4e,False),0x1a2f38:("je",head,True)})
        require(len(path)==n and path.count(0x1a2ee9)==1 and path.count(0x1a2f30)==1,
                "different interrupted poll retry")

    acquire = routine("v3_recipient_origin::pipeline::acquire")
    for target,sites in [(0x1a23a0,[0x1a3f11,0x1a4469]),(0x1a2520,[0x1a458e,0x1a45fe])]:
        require([pc for pc,(op,args) in acquire.code.items() if op=="call" and args.startswith(f"{target:x} ")]
                == sites,"different constructor or wait sites")
    return len(created),len(success),64,65,49,52


def check(image):
    original = image.read_bytes()
    pin = sha256(original).hexdigest()
    require(pin in (PIN,BLOCKING), "different enrolled origin")
    replay = check_body if pin==PIN else blocking_body
    result = replay(image)
    section = re.search(r"^\s*\d+ \.text\s+\w+\s+(\w+)\s+\w+\s+(\w+)\s+", output("objdump", "-h", image), re.M)
    require(section, "missing text mapping")
    base, offset = (int(x,16) for x in section.groups())
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"mutated"
        # Split the multi-prefix alignment NOP into two retired instructions,
        # and independently change expiration at deadline equality.
        controls = ([(0x1a1e33,b"\x66",b"\x90"), (0x1a1e7a,b"\x0f\x8e",b"\x0f\x8c")] if pin==PIN else
                    [(0x1a2e71,b"\x66",b"\x90"), (0x1a2f64,b"\xef",b"\xff")])
        for address, old, new in controls:
            pos = offset + address - base
            require(original[pos:pos+len(old)] == old, "stale negative control")
            path.write_bytes(original[:pos]+new+original[pos+len(old):])
            try:
                replay(path)
            except ValueError:
                continue
            raise ValueError("undetected wait mutation at " + hex(address))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("origin", type=Path)
    counts = check(parser.parse_args().origin)
    if len(counts)==6:
        create,wrapper,ready,expired,interrupted,alternate = counts
        print(f"pidfd constructor {create}, wait wrapper {wrapper}, readiness {ready} or {expired} at expiry, "
              f"retry {interrupted} or {alternate} after alternate error dispatch. Callees excluded. Both controls rejected.")
        raise SystemExit(0)
    base,retry = counts
    print(f"Successful Process::wait wrapper: {base} + {retry} * pending returns. "
          "Callee instructions excluded. Both native controls rejected.")
