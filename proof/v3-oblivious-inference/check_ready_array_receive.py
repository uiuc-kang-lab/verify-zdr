"""Count a capacity-one receive with a ready slot, successful CAS and no waiters."""
from pathlib import Path
import re
import sys

from check_bpe_tables_native import indirect_target
from check_bpe_workspace import instruction_count
from check_cache import instructions
from check_detached_aead_count import PRIOR, musl_calls
from check_wipe import block


def ready_receive(image, worker):
    start = min(worker)
    block(worker, start, "push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x888,%rsp")
    block(worker, start + 0x1b, f"""lea 0x468(%rsp),%rdi
mov %r14,%rsi
mov $0xffffffff,%ecx
test %rbx,%rbx
je {start + 0x4d:x}""")
    entry = int(worker[start + 0x4d][1].removeprefix("call "), 16)
    name = image.names[entry]
    assert "4mpmc5array" in name and "4recv" in name
    recv = instructions(image.path, name, "t")
    assert min(recv) == entry
    block(recv, entry, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x498,%rsp
mov %rsi,%r14
mov %rdi,0x28(%rsp)""")
    # Slot stamp = head + 1, the only slot wraps at capacity 1, and
    # cmpxchg on the channel head succeeds on this first attempt.
    block(recv, entry+0xbb, f"""mov 0x0(%r13,%rdi,1),%r9
lea 0x1(%rbp),%r10
cmp %r9,%r10
jne {entry+0x130:x}
inc %r8
cmp 0x180(%r14),%r8
jb {entry+0xe2:x}""")
    block(recv, entry+0xe2, f"mov %rbp,%rax\nlock cmpxchg %r9,(%r14)\nje {entry+0x368:x}")
    block(recv, entry+0x368, """add %rdi,%r13
mov %r13,0x50(%rsp)
add 0x188(%r14),%rbp
mov %rbp,0x58(%rsp)
lea 0x8(%r13),%rsi
lea 0x78(%rsp),%rdi
mov $0x41c,%edx""")
    block(recv, entry+0x390, f"""mov %rbp,0x0(%r13)
movzbl 0x138(%r14),%eax
test %al,%al
jne {entry+0x615:x}""")
    block(recv, entry+0x615, "mov 0x28(%rsp),%rbx\nlea 0x1(%rbx),%rdi\nlea 0x78(%rsp),%rsi\nmov $0x41c,%edx")
    block(recv, entry+0x62e, """xor %eax,%eax
mov %al,(%rbx)
mov %rbx,%rax
add $0x498,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    copy, = (pc for pc, symbol in image.names.items() if symbol == "memcpy")
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image as MuslImage
    costs = musl_calls(MuslImage(image.path), {("memcpy",1052)})["memcpy_1052"]["by_destination_mod_8"]
    # Both frames save six registers and subtract 8 mod 16, aligning their
    # respective stacks. The destinations are recv RSP+0x78 and worker RSP+0x469.
    callees = {}
    for site, destination in ((0x38a,0x78), (0x628,0x469)):
        pc = entry + site
        assert indirect_target(image, recv[pc]) == copy
        # Give each call edge its own summary for its destination alignment.
        recv[pc] = recv[pc][0], f"call {site:x}"
        callees[site] = costs[destination%8]["instructions"]
    branches = {0xc7:(0,1), 0xd3:(0,1), 0xea:(1,1), 0x39e:(1,1)}
    count = instruction_count(recv, branches, callees)
    return count


def check(image, worker):
    count = ready_receive(image, worker)
    source = Path(__file__).with_name("worker_instruction_count.rs").read_text()
    expected, = re.findall(r"pub const READY_ARRAY_RECEIVE:u64=(\d+);", source)
    assert count == int(expected)
    # A shifted caller destination would change the second copy's head/tail
    # costs, even if the branch schedule were identical.
    pc = min(worker) + 0x1b
    changed = worker.copy()
    changed[pc] = worker[pc][0], "lea 0x469(%rsp),%rdi"
    try:
        ready_receive(image, changed)
    except ValueError as error:
        if "lea" not in str(error):
            raise
    else:
        raise ValueError("accepted a shifted queue receive output")
