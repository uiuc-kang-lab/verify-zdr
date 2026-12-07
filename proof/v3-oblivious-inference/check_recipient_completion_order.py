"""Check normal control flow to the public NSM issuer in the enrolled x86-64 guest."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

SERVICE_BOUND = "89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62"
PINS = {
    SERVICE_BOUND,
    "a6366dc7d2e4ee5cd77f5f412210fb5305fbe6ff235a36525cc55d39c18c40b6",
    "f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def output(*args):
    return subprocess.check_output(args, text=True)


class Routine:
    def __init__(self, image, address, size):
        listing = output("objdump", "-dw", "--no-show-raw-insn",
                         f"--start-address={address}", f"--stop-address={address + size}", image)
        self.code = {}
        for pc, op, args in re.findall(r"^\s*([0-9a-f]+):\s+(\S+)[ \t]*(.*)$", listing, re.M):
            self.code[int(pc, 16)] = (op, args)
        self.entry = address
        self.edges = {}
        previous = None
        for pc in reversed(self.code):
            op, args = self.code[pc]
            edges = set()
            if op.startswith("j"):
                edges.add(int(args.split()[0], 16))
            if op not in ("jmp", "ret", "ud2", "int3") and previous is not None:
                edges.add(previous)
            self.edges[pc] = edges
            previous = pc
        require(address in self.code and all(dst in self.code for edges in self.edges.values()
                                             for dst in edges), "unexpected control transfer")

    def reaches(self, start, dest, blocked=None):
        todo = [start]
        seen = set()
        while todo:
            pc = todo.pop()
            if pc == blocked or pc in seen:
                continue
            if pc == dest:
                return True
            seen.add(pc)
            todo.extend(self.edges[pc])
        return False

    def instruction(self, offset, opcode, prefix):
        pc = self.entry + offset
        op, args = self.code[pc]
        require(op == opcode and args.startswith(prefix), f"unexpected instruction at {pc:x}")
        return pc


def check_body(image, pin):
    service_bound = pin == SERVICE_BOUND
    symbols = {name: (int(addr, 16), int(size, 16)) for addr, size, name in re.findall(
        r"^(\w+) (\w+) [tT] (.*)$", output("nm", "-nSC", image), re.M)}
    reloc = {int(slot, 16): int(value, 16) for slot, value in re.findall(
        r"^(\w+)\s+\w+ R_X86_64_RELATIVE\s+(\w+)$", output("readelf", "-Wr", image), re.M)}
    def routine(name):
        return Routine(image, *symbols[name])

    def call(body, offset, symbol):
        addr = body.instruction(offset, "call", "")
        args = body.code[addr][1]
        if args.startswith("*"):
            slot = re.search(r"# ([0-9a-f]+) ", args)
            require(slot is not None, "unresolved indirect call")
            target = reloc[int(slot[1], 16)]
        else:
            target = int(args.split()[0], 16)
        require(target == symbols[symbol][0], f"wrong callee at {addr:x}")
        return addr

    parent = routine("v3_recipient_origin::guest::qualify")
    sink = call(parent, 0x61e if service_bound else 0x5fd, "confined_nitro::recipient::completion_guest")
    require(parent.reaches(parent.entry, sink), "unreachable completion")
    def dominates(body, point, target):
        require(not body.reaches(body.entry, target, point), f"control can bypass {point:x}")

    finish_name = "<v3_recipient_origin::guest::RecipientProcess>::finish"
    # Each Result discriminant immediately follows its call. Check both the
    # successful successor's dominance and the error successor's exclusion.
    gates = [
        (0x470, "v3_recipient_origin::pipeline::acquire", 0x475, "cmpb", "$0x1,0x330(%rsp)",
         0x47d, "jne", 0x4a1, 0x47f),
        (0x51f, "confined_nitro::recipient::send_guest::<std::os::unix::net::stream::UnixStream>",
         0x524, "test", "%rax,%rax", 0x527, "je", 0x56f, 0x529),
        (0x5d0, finish_name, 0x5d5, "test", "%rax,%rax", 0x5d8, "jne", 0x5de, 0x221),
    ]
    if service_bound:
        gates = [
            (0x473, gates[0][1], 0x478, "cmpb", "$0x1,0x340(%rsp)", 0x480, "jne", 0x4a4, 0x482),
            (0x53b, gates[1][1], 0x540, "test", "%rax,%rax", 0x543, "je", 0x58b, 0x545),
            (0x5ec, finish_name, 0x5f1, "test", "%rax,%rax", 0x5f4, "jne", 0x5fa, 0x224),
        ]
        # The successful acquire result contains slots followed by the
        # exact 32-byte commitment. Its two halves live across send and wait
        # in a separate parent stack range; the signer receives that address.
        for offset, opcode, operand in [
            (0x502,"lea","0x37e1(%rsp),%rax"),(0x50a,"movups","(%rax),%xmm0"),
            (0x50d,"movups","0x10(%rax),%xmm1"),(0x511,"movaps","%xmm1,0x60(%rsp)"),
            (0x516,"movaps","%xmm0,0x50(%rsp)"),(0x60e,"lea","0x50(%rsp),%rcx"),
            (0x616,"mov","0x28(%rsp),%rsi"),(0x61b,"mov","%rbx,%rdx"),
        ]:
            dominates(parent,parent.instruction(offset,opcode,operand),sink)
    for offset, name, check_offset, op, operand, jump, branch, success, failure in gates:
        point = call(parent, offset, name)
        compare = parent.instruction(check_offset, op, operand)
        cond = parent.instruction(jump, branch, "")
        good, bad = parent.entry + success, parent.entry + failure
        require(parent.edges[point] == {compare} and parent.edges[compare] == {cond}
                and parent.edges[cond] == {good, bad}, "unexpected result dispatch")
        for pc in (point, cond, good):
            dominates(parent, pc, sink)
        require(not parent.reaches(bad, sink), "error reaches signing")
    dominates(parent, call(parent, 0x609 if service_bound else 0x5ed, "v3_recipient_origin::guest::transaction"), sink)

    # After send_guest returns, both success and error scrub one stack range.
    # Check the complete loop and its stride. Rust moves can leave other copies.
    wipes = ((0x550,0x14f0),(0x58b,0x340)) if service_bound else ((0x534,0x14c0),(0x56f,0x330))
    success_wipe = None
    for start, base in wipes:
        init = parent.instruction(start, "xor", "%eax,%eax")
        first = parent.entry + start + 2
        require(parent.edges[init] == {first}, "wrong wipe entry")
        pc = first
        for n in range(5):
            require(parent.code[pc] == ("movb", f"$0x0,{base+n:#x}(%rsp,%rax,1)"),
                    "different wipe store")
            pc, = parent.edges[pc]
        for expected in (("add", "$0x5,%rax"), ("cmp", "$0x1180,%rax")):
            require(parent.code[pc] == expected, "different wipe induction")
            pc, = parent.edges[pc]
        op, args = parent.code[pc]
        require(op == "jne" and int(args.split()[0], 16) == first, "different wipe termination")
        if start == gates[1][7]:  # Target of the checked send-success edge.
            success_wipe = dict(initial=1, iteration=sum(first<=addr<=pc for addr in parent.code),
                                stride=5, bytes=0x1180)
    require(success_wipe is not None,"missing successful stack wipe")

    child = routine(finish_name)
    wait = call(child, 0x1a, "<std::process::Child>::wait")
    success = child.instruction(0xba, "xor", "%r14d,%r14d")
    for offset, op, operand in [(0x20, "cmpb", "$0x0,(%rsp)"), (0x24, "je", ""),
                                (0x2d, "mov", "0x4(%rsp),%r12d"),
                                (0x83, "test", "%r12d,%r12d"), (0x86, "je", "")]:
        dominates(child, child.instruction(offset, op, operand), success)
    dominates(child, wait, success)
    require(child.reaches(child.entry, success) and not child.reaches(child.entry+0x26, success)
            and not child.reaches(child.entry+0x88, success), "wait error or nonzero exit accepted")
    return success_wipe


def check(image):
    data = image.read_bytes()
    pin = sha256(data).hexdigest()
    require(pin in PINS, "different guest executable")
    wipe=check_body(image,pin)
    if pin == SERVICE_BOUND:
        section = re.search(r"^\s*\d+ \.text\s+\w+\s+(\w+)\s+\w+\s+(\w+)\s+",
                            output("objdump","-h",image),re.M)
        require(section, "missing text mapping")
        base, offset = (int(x,16) for x in section.groups())
        with TemporaryDirectory() as tmp:
            changed = Path(tmp)/"origin"
            for pc, old, new in [
                (0x1ac6e4, b"\x0f\x85", b"\x0f\x84"), # sign after an unsuccessful child
                (0x1ac6fe, bytes.fromhex("488d4c2450"), bytes.fromhex("488d4c2460")),
            ]:
                pos = pc-base+offset
                require(data[pos:pos+len(old)]==old, "different control site")
                changed.write_bytes(data[:pos]+new+data[pos+len(old):])
                try:
                    check_body(changed,pin)
                except ValueError as exc:
                    require("unexpected instruction" in str(exc), "unexpected control failure")
                else:
                    raise ValueError("undetected completion-order mutation")

    return wipe


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    check(cli.parse_args().image)
    print("Checked compiled acquisition, authenticated send, child wait and completion order.")
