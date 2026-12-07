"""Check the service's initialization argument and explicit FP-control writers."""
from pathlib import Path
import re
import tempfile

from check_cache import instructions
from check_sqrt import output
from check_timed_poll import dominates
from check_wipe import block
from compare_stack_wipe import symbols


def initialization_argument(image, initializer):
    names = symbols(image)
    session, = [name for name in names.values()
                if "13LinuxPlatform" in name and name.endswith("8Platform7session")]
    serve, = [pc for pc, name in names.items()
              if "14confined_nitro8protocol11serve_modelNCNv" in name
              and name.startswith("_RINvNtCs")]
    code = instructions(image, session, "t")
    call, = [pc for pc, (_, asm) in code.items() if asm == f"call {serve:x}"]
    start = call - 0x30
    end, lea = code[start]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rax", lea)
    if not disp or end + int(disp[1], 16) != initializer:
        raise ValueError("different initialization argument")
    nxt, aux = code[end]
    if not re.fullmatch(r"lea -?0x[0-9a-f]+\(%rip\),%r8", aux):
        raise ValueError("different adjacent argument setup")
    block(code, nxt, f"""lea 0x4(%rsp),%rdi
lea 0x120(%rsp),%rsi
lea 0x1c(%rsp),%rdx
lea 0x340(%rsp),%r9
mov $0x1,%ecx
push %rax
push %r15
call {serve:x}""")
    # Require every instruction in the setup on every path to this call.
    pc = start
    while pc != call:
        nxt = code[pc][0]
        dominates(code, call, (pc, nxt))
        pc = nxt
    callee = instructions(image, names[serve], "t")
    block(callee, serve, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x978,%rsp
mov %r9,%rbp
mov %rdx,%rbx
mov %rdi,%r15
mov 0x9b8(%rsp),%r14""")
    # 6 pushes + frame + return PC + first stack argument.
    assert 6 * 8 + 0x978 + 8 + 8 == 0x9b8
    return hex(call)


def explicit_writers(image, initializer):
    sections = {}
    rows = output("objdump", "-h", image).splitlines()
    for i, row in enumerate(rows):
        if "CODE" in row.split(", "):
            _, name, size, addr, *_ = rows[i-1].split()
            sections[name] = int(addr, 16), int(size, 16)
    required = {".text", ".init", ".fini"}
    if set(sections) not in (required, required | {".plt", ".plt.got"}):
        raise ValueError("different executable sections")
    # Use -z so a skipped zero range cannot silently escape the inventory.
    cursors = {name: start for name, (start, _) in sections.items()}
    writers = []
    owner = section = None
    for line in output("objdump", "-dwz", image).splitlines():
        if line.startswith("Disassembly of section "):
            section = line.split()[-1].rstrip(":")
            owner = None
            continue
        label = re.fullmatch(r"[0-9a-f]+ <(.+)>:", line)
        if label:
            owner = label[1]
            continue
        fields = line.strip().split("\t")
        if len(fields) != 3:
            continue
        pc = int(fields[0].rstrip(":"), 16)
        if pc != cursors[section]:
            raise ValueError("noncontiguous executable section")
        cursors[section] += len(bytes.fromhex(fields[1]))
        words = fields[2].split()
        while words[0] in {"cs", "ss", "ds", "es", "gs", "fs", "rep", "repz", "repnz",
                           "bnd", "lock", "notrack", "data16", "addr32", "rex.W"}:
            words.pop(0)
        op = words[0]
        if op in {"(bad)", ".byte"}:
            raise ValueError("incomplete instruction decode")
        if (op in {"ldmxcsr", "vldmxcsr", "rsm", "fldcw", "fldenv", "frstor", "finit",
                   "fninit", "fsave", "fnsave", "fstenv", "fnstenv"}
                or op.startswith(("fxrstor", "xrstor"))):
            writers.append((owner, pc, op))
    if any(cursors[name] != start + size for name, (start, size) in sections.items()):
        raise ValueError("incomplete executable section")
    routine = symbols(image)[initializer]
    expected = [(routine, initializer + 0x1a, "ldmxcsr"),
                (routine, initializer + 0x1d, "fldcw")]
    other = [(name, pc, op) for name, pc, op in writers if name == "fmt_fp"]
    if [op for _, _, op in other] != ["fldcw"] * 4 or writers != expected + other:
        raise ValueError("different explicit floating-point control writers")
    return dict(decoded_bytes=sum(size for _, size in sections.values()),
                mxcsr_writer=hex(initializer + 0x1a), fmt_fp_x87_writes=len(other))

def mutation_controls(image, initializer, call, readback):
    text, = [row.split() for row in output("objdump", "-h", image).splitlines()
             if row.split()[1:2] == [".text"]]
    bias = int(text[5], 16) - int(text[3], 16)
    store, = [pc for pc, (_, asm) in readback.items() if asm == "stmxcsr (%rax)"]
    mutations = [
        (int(call, 16) - 0x30, b"\x48\x8d\x05", 3, initialization_argument,
         "different initialization argument"),
        (store, b"\x0f\xae\x18", 2, explicit_writers,
         "different explicit floating-point control writers"),
    ]
    with tempfile.TemporaryDirectory() as directory:
        changed = Path(directory) / "service"
        for pc, prefix, byte, checker, expected in mutations:
            data = bytearray(image.read_bytes())
            offset = pc + bias
            if data[offset:offset+len(prefix)] != prefix:
                raise ValueError("different mutation site")
            # Redirect the RIP-relative address or replace STMXCSR with LDMXCSR.
            data[offset+byte] ^= 8 if pc == store else 1
            changed.write_bytes(data)
            try:
                checker(changed, initializer)
            except ValueError as exc:
                if str(exc) != expected:
                    raise
            else:
                raise ValueError("accepted changed floating-point machine code")
