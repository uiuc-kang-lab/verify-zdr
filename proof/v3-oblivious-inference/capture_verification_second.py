"""Record the native attestation clock return during one bounded V3 exchange."""
import argparse
from contextlib import ExitStack, contextmanager
import os
from pathlib import Path
import subprocess
import sys
import uuid

from addressed_reference import digest
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_wipe import block
from compare_response_decoder import Image
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT


def check_clock_use(image, authority, early):
    def symbol(fragment):
        address, = (addr for addr, name in image.names.items() if fragment in name)
        return address

    caller = symbol("10Primitives15verify_evidence")
    verify = symbol("22attestation_acceptance6verifyNt")
    path = symbol("16attestation_path6verifyNt")
    code = instructions(image.path, image.names[caller], "t")
    assert indirect_target(image, code[caller+0x21]) == authority
    block(code, caller+0x27, f"cmp $0x1,%rax\njne {caller+0x57:x}\nmov %rdx,(%rsp)")
    block(code, caller+0x4b, f"call {verify:x}")
    # Both a missing clock value and an attestation error return no claims.
    block(code, caller+0x50, f"""cmpb $0x1,0x10(%rsp)
jne {caller+0x63:x}
movq $0xffffffffffffffff,(%rbx)
jmp {caller+0x127:x}""")
    block(code, caller+0x127, """mov %rbx,%rax
add $0xe8,%rsp
pop %rbx
pop %r12
pop %r14
pop %r15
ret""")
    frame = 0x268 if early else 0x238
    rejected = verify + (0x347 if early else 0x317)
    code = instructions(image.path, image.names[verify], "t")
    block(code, verify, f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub ${frame:#x},%rsp""")
    # Six saved registers and one return address precede the caller's slot.
    block(code, verify+0x96, f"mov {frame + 7*8:#x}(%rsp),%rbx")
    block(code, verify+0xbe, f"""test %rax,%rax
sete %cl
movabs $0x4189374bc6a7ef,%rdx
cmp %rdx,%rbx
seta %dl
or %cl,%dl
jne {rejected:x}
imul $0x3e8,%rbx,%rcx
mov %rcx,%rdx
sub %rax,%rdx
mov %rdx,%rsi
neg %rsi
xor %edi,%edi
cmp $0x7531,%rsi
setb %dil
xor %esi,%esi
cmp $0x493e1,%rdx
setb %sil
cmp %rax,%rcx
cmovae %esi,%edi
test %dil,%dil
je {rejected:x}""")
    block(code, verify+0x138, f"""push %rbx
lea {0x190 if early else 0x160:#x}(%rsp),%rax
push %rax
call {path:x}""")


    # In path::verify the two pushed arguments are above the six saved
    # registers and the return address. The second is the recorded time.
    code = instructions(image.path, image.names[path], "t")
    block(code, path, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x658,%rsp""")
    time_error = path + 0x1de
    block(code, path+0x1c6, f"""mov 0x698(%rsp),%rcx
cmp %rdx,%rcx
setb %al
cmp %r12,%rcx
seta %cl
or %al,%cl
je {path+0x1ec:x}
mov 0x18(%rsp),%rdi
movb $0x4,0x8(%rdi)""")
    block(code, path+0x49e, f"""mov 0x698(%rsp),%rdx
cmp %rax,%rdx
setb %al
cmp %rcx,%rdx
seta %cl
or %al,%cl
jne {time_error:x}""")
    block(code, path+0x81a, f"""mov 0x698(%rsp),%rax
mov %rbp,0x120(%rsp)
cmp %rbp,%rax
jb {time_error:x}
cmp %rcx,%rax
ja {time_error:x}""")

def clock_site(client):
    pin = digest(client)
    if pin not in (EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT):
        raise ValueError("expected a pinned V3 client")
    image = Image(client, pin)
    start, = (addr for addr, name in image.names.items()
              if "14NativeVerifier" in name and name.endswith("9Authority3now"))
    code = instructions(client, image.names[start], "T")
    assert image.names[indirect_target(image, code[start+4])].endswith("10SystemTime3now")
    block(code, start+0xa, """mov %rax,(%rsp)
mov %edx,0x8(%rsp)
lea 0x10(%rsp),%rdi
mov %rsp,%rsi
xor %edx,%edx
xor %ecx,%ecx""")
    assert image.names[indirect_target(image, code[start+0x1e])].endswith("10SystemTime14duration_since")
    # The final basic block loads the duration result into RAX (tag) and
    # RDX (seconds), flips the tag into Option form, restores RSP and returns.
    tail = bytes.fromhex("488b442410 488b542418 4883f001 4883c428 c3")
    assert image.data(".text", start + 0x24, len(tail)) == tail
    check_clock_use(image, start, pin == EARLY_CUTOFF_CLIENT)
    address, _, offset = image.sections[".text"]
    return start + 0x24 + len(tail) - 1 - address + offset


def write(path, value, append=False):
    redirection = '>>' if append else '>'
    subprocess.run(["sudo", "-n", "sh", "-c", 'printf "%s\\n" "$1" ' + redirection + ' "$2"',
                    "write-clock-probe", value, path], check=True)


@contextmanager
def record_clock_returns(client, output):
    client = client.resolve()
    site = clock_site(client)
    if any(c.isspace() for c in os.fspath(client)):
        raise ValueError("tracefs requires a whitespace-free executable path")
    name = "v3clock_" + uuid.uuid4().hex
    root = Path("/sys/kernel/tracing")
    instance = root / "instances" / name
    with output.open("x") as dest, ExitStack() as cleanup:
        subprocess.run(["sudo", "-n", "mkdir", instance], check=True)
        cleanup.callback(subprocess.run, ["sudo", "-n", "rmdir", instance], check=True)
        write(root / "uprobe_events", f"p:{name}/clock_return {client}:{site:#x} tag=%ax:u64 second=%dx:u64", True)
        cleanup.callback(write, root / "uprobe_events", f"-:{name}/clock_return", True)
        enable = instance / "events" / name / "clock_return" / "enable"
        declarations = subprocess.check_output(["sudo", "-n", "cat", root / "uprobe_events"], text=True)
        declaration, = (line for line in declarations.splitlines() if line.startswith(f"p:{name}/clock_return "))
        dest.write("# probe: " + declaration + "\n")
        dest.flush()
        write(enable, "1")
        try:
            yield
        finally:
            write(enable, "0")
        subprocess.run(["sudo", "-n", "cat", instance / "trace"], stdout=dest, check=True)


def capture(client, output, command):
    with record_clock_returns(client, output):
        subprocess.run(command, check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("command", nargs=argparse.REMAINDER)
    args = cli.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        sys.exit("expected an exchange capture command")
    capture(args.client, args.output, command)
