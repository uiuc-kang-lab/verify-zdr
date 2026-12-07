"""Replay the ordinary stamped AF_UNIX datagram path in the enrolled host boot image."""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import zlib


IMAGE = "fce896c2513343efba5cb5ca6d4d2dde8f76d23b6abd7fd7e2a2acbc59d95eb6"
SYMBOLS = "407be744b0ffb3f56fca0c5af934a8597c321f2012fe922334b9e5dd72949474"
ELF = "97dec303a2b6d3f24474cc451288bdfb3ed12f97dd3629bb6fb2e630bcaf1bdf"
BUILD_ID = "97f13a33df28aa1e1bd0de40f9c9e0bc626384f5"


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected digest for {path.name}")
    return data


def unpack(image):
    for match in re.finditer(b"\x1f\x8b\x08", image):
        decoder = zlib.decompressobj(31)
        try:
            data = decoder.decompress(image[match.start():])
        except zlib.error:
            continue
        if decoder.eof and hashlib.sha256(data).hexdigest() == ELF:
            return data
    raise ValueError("enrolled executable payload missing")


def build_id(notes):
    offset = 0
    while offset + 12 <= len(notes):
        namesz, descsz, kind = struct.unpack_from("<III", notes, offset)
        offset += 12
        name = notes[offset:offset+namesz]
        offset += (namesz+3) & ~3
        value = notes[offset:offset+descsz]
        offset += (descsz+3) & ~3
        if name == b"GNU\0" and kind == 3:
            return value.hex()
    raise ValueError("missing GNU build identifier")


def instructions(exe, start, stop):
    code = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
        f"--start-address={start}", f"--stop-address={stop}", exe], text=True)
    return [" ".join(match[1].split()) for line in code.splitlines()
            if (match := re.fullmatch(r"\s*[a-f0-9]+:\s+(.*)", line))]


def receive_path(exe, symbols):
    def block(name, start, stop, expected):
        base = symbols[name]
        rows = instructions(exe,base+start,base+stop)
        if rows != expected.strip().splitlines():
            raise ValueError(f"unexpected {name} queue path at offset {start:#x}")

    lock = symbols["_raw_spin_lock_irqsave"]
    unlock = symbols["_raw_spin_unlock_irqrestore"]
    block("skb_queue_tail",0x5,0x46,f"""
push %r12
lea 0x14(%rdi),%r12
push %rbp
mov %rsi,%rbp
push %rbx
mov %rdi,%rbx
mov %r12,%rdi
call {lock:#x}
mov %r12,%rdi
mov %rax,%rsi
mov 0x8(%rbx),%rax
mov %rbx,0x0(%rbp)
mov %rax,0x8(%rbp)
mov %rbp,0x8(%rbx)
mov %rbp,(%rax)
mov 0x10(%rbx),%eax
add $0x1,%eax
mov %eax,0x10(%rbx)
pop %rbx
pop %rbp
pop %r12
jmp {unlock:#x}""")
    recv = symbols["__unix_dgram_recvmsg"]
    entry = symbols["unix_dgram_recvmsg"]
    block("unix_dgram_recvmsg",0x5,0x23,f"""
mov 0x18(%rdi),%rdi
mov 0x28(%rdi),%rax
cmp ${symbols['unix_dgram_proto']:#x},%rax
je {entry+0x1e:#x}
mov 0x70(%rax),%rax
jmp {symbols['__x86_indirect_thunk_rax']:#x}
jmp {recv:#x}""")
    block("__unix_dgram_recvmsg",0x4c,0x65,f"""
mov %rdi,%rbp
mov %ecx,%r13d
xor %eax,%eax
test $0x40,%cl
je {recv+0x1ce:#x}
mov %r13d,%r14d
mov %rax,0x30(%rsp)""")
    block("__unix_dgram_recvmsg",0x1ce,0x1da,f"""
mov 0x110(%rdi),%rax
jmp {recv+0x5d:#x}""")
    block("__unix_dgram_recvmsg",0xe8,0xf7,f"""
mov %r12,%rdi
call {symbols['mutex_lock']:#x}
xor %eax,%eax
test %r14d,%r14d
je {recv+0x79:#x}""")
    block("__unix_dgram_recvmsg",0x65,0xa2,f"""
lea 0x330(%rbp),%r12
lea 0xa8(%rbp),%rbx
and $0x2,%r14d
jmp {recv+0xe8:#x}
lea 0x28(%rsp),%r9
lea 0x24(%rsp),%r8
mov %r13d,%edx
mov %rbx,%rsi
lea 0x20(%rsp),%rcx
mov %rbp,%rdi
mov %eax,0x20(%rsp)
call {symbols['__skb_try_recv_datagram']:#x}
mov %rax,%r15
test %rax,%rax
jne {recv+0x102:#x}""")
    block("__skb_try_recv_datagram",0x64,0x9f,f"""
lea 0x14(%rbx),%r12
mov %rax,0x10(%rsp)
mov %r12,%rdi
call {lock:#x}
mov 0x8(%rsp),%rdx
mov %rbp,%r8
mov %rbx,%rdi
mov 0x4(%rsp),%esi
mov %rax,%r13
lea 0x24(%rsp),%rcx
call {symbols['__skb_try_recv_from_queue']:#x}
mov %r13,%rsi
mov %r12,%rdi
mov %rax,%r15
call {unlock:#x}""")
    block("__skb_try_recv_datagram",0x15,0x20,"""
mov %rsi,%rbx
sub $0x30,%rsp
mov %edx,0x4(%rsp)""")
    take = symbols["__skb_try_recv_from_queue"]
    block("__skb_try_recv_from_queue",0x5,0x2b,f"""
and $0x2,%esi
push %r14
mov %rdi,%rax
push %r13
push %r12
push %rbp
mov %rdx,%rbp
push %rbx
mov 0x8(%rdi),%rdx
jne {take+0x3e:#x}
mov %rdx,(%r8)
mov (%rdi),%r12
cmp %r12,%rdi
jne {take+0x165:#x}""")
    # Default negative peek offset, nonempty head with nonzero length,
    # valid live reference count. This path borrows the head under the lock.
    block("__skb_try_recv_from_queue",0x3e,0x5e,f"""
mov 0x0(%rbp),%ebx
mov %rcx,%r13
test %ebx,%ebx
jns {take+0xb0:#x}
mov %rdx,(%r8)
mov (%rdi),%r12
cmp %r12,%rdi
je {take+0x2b:#x}
mov 0x70(%r12),%edx
xor %ebx,%ebx
test %edx,%edx
jne {take+0x73:#x}""")
    block("__skb_try_recv_from_queue",0x73,0x9d,f"""
lea 0xdc(%r12),%rdi
mov $0x1,%eax
lock xadd %eax,0xdc(%r12)
test %eax,%eax
je {take+0x147:#x}
lea 0x1(%rax),%edx
or %eax,%edx
js {take+0x138:#x}""")
    block("__skb_try_recv_from_queue",0x165,0x196,f"""
mov 0x10(%rax),%ecx
xor %ebx,%ebx
lea -0x1(%rcx),%edx
mov %edx,0x10(%rax)
mov (%r12),%rdx
mov 0x8(%r12),%rax
movq $0x0,(%r12)
movq $0x0,0x8(%r12)
mov %rax,0x8(%rdx)
mov %rdx,(%rax)
jmp {take+0x9d:#x}""")
    block("__skb_try_recv_from_queue",0x9d,0xb0,f"""
mov %ebx,0x0(%rbp)
mov %r12,%rax
pop %rbx
pop %rbp
pop %r12
pop %r13
pop %r14
jmp {symbols['__x86_return_thunk']:#x}""")
    block("__unix_dgram_recvmsg",0x173,0x1a5,f"""
mov (%rsp),%rax
mov %ebx,%ecx
mov %r15,%rdi
lea 0x10(%rax),%rdx
call {symbols['skb_copy_datagram_iter']:#x}
mov %eax,0x24(%rsp)
test %eax,%eax
je {recv+0x1da:#x}
mov %r15,%rsi
mov %rbp,%rdi
call {symbols['skb_free_datagram']:#x}
mov %r12,%rdi
call {symbols['mutex_unlock']:#x}
mov 0x24(%rsp),%r8d""")
    stamp = symbols["__sock_recv_timestamp"]
    block("__unix_dgram_recvmsg",0x1da,0x1f2,f"""
mov 0x60(%rbp),%rax
test $0x8,%ah
je {recv+0x1f2:#x}
mov (%rsp),%rdi
mov %r15,%rdx
mov %rbp,%rsi
call {stamp:#x}""")
    # SO_TIMESTAMPNS_NEW, ordinary already-stamped packet, successful cmsg.
    block("__sock_recv_timestamp",0x3d,0xaf,f"""
mov 0x60(%rsi),%rax
lea 0x10(%r13),%r9
mov 0x60(%rsi),%r15
test $0x8,%ah
je {stamp+0xb9:#x}
mov 0x20(%rdx),%rdi
test %rdi,%rdi
je {stamp+0x202:#x}
mov 0x60(%r12),%rax
shr $0x1a,%r15
and $0x1,%r15d
test $0x10,%ah
je {stamp+0x22a:#x}
mov %r10d,0x4(%rsp)
mov %r9,0x8(%rsp)
test %r15b,%r15b
je {stamp+0x2e4:#x}
call {symbols['ns_to_timespec64']:#x}
mov $0x10,%ecx
mov %rax,0x18(%rsp)
lea 0x18(%rsp),%r8
mov %rdx,0x20(%rsp)
mov $0x40,%edx
mov $0x1,%esi
mov %r14,%rdi
call {symbols['put_cmsg']:#x}""")
    cmsg = symbols["put_cmsg"]
    # Native cmsg header is 16 bytes. Limit the data copy to the available
    # suffix, set MSG_CTRUNC on a short buffer, then copy in address order.
    block("put_cmsg",0x32,0x5b,f"""
mov 0x48(%rdi),%rdx
cmp $0xf,%rdx
jbe {cmsg+0xa7:#x}
lea 0x10(%rcx),%ecx
movslq %ecx,%rcx
cmp %rcx,%rdx
jae {cmsg+0x50:#x}
or $0x8,%eax
movslq %edx,%rcx
mov %eax,0x44(%rdi)
lea -0x10(%rcx),%r12
testb $0x1,0x40(%r13)
jne {cmsg+0xd4:#x}""")
    block("put_cmsg",0x116,0x15a,f"""
mov %rcx,(%rbx)
mov %r15d,0x8(%rbx)
mov %r9d,0xc(%rbx)
lea 0x10(%rbx),%rax
cmp $0x7,%r12
jbe {cmsg+0x143:#x}
mov (%r8),%rdx
mov %rdx,(%rax)
sub $0x8,%r12
add $0x8,%rax
add $0x8,%r8
cmp $0x7,%r12
ja {cmsg+0x12b:#x}
cmp $0x3,%r12
jbe {cmsg+0x15a:#x}
mov (%r8),%edx
mov %edx,(%rax)
add $0x4,%rax
add $0x4,%r8
sub $0x4,%r12""")
    # Successful native userspace copy writes the remaining halfword/byte,
    # then advances by capped CMSG_SPACE. It skips the final alignment bytes.
    block("put_cmsg",0x15a,0x186,f"""
cmp $0x1,%r12
jbe {cmsg+0x173:#x}
movzwl (%r8),%edx
mov %dx,(%rax)
add $0x2,%rax
add $0x2,%r8
sub $0x2,%r12
test %r12,%r12
je {cmsg+0x17e:#x}
movzbl (%r8),%edx
mov %dl,(%rax)
nop
nop
nop
jmp {cmsg+0x75:#x}""")
    block("put_cmsg",0x75,0xb0,f"""
movslq %r14d,%rax
mov 0x48(%r13),%rdx
mov 0x38(%r13),%rcx
add $0x7,%rax
and $0xfffffffffffffff8,%rax
add $0x10,%rax
cmp %rdx,%rax
cmova %rdx,%rax
cltq
add %rax,%rcx
sub %rax,%rdx
xor %eax,%eax
mov %rcx,0x38(%r13)
mov %rdx,0x48(%r13)
jmp {cmsg+0xb0:#x}
or $0x8,%eax
mov %eax,0x44(%r13)
xor %eax,%eax""")
    # Datagram -> receive cookie -> namespace-mapped struct ucred.
    block("__unix_dgram_recvmsg",0x1fb,0x226,f"""
mov 0x30(%r15),%rax
movq $0x0,0x48(%rsp)
mov 0x28(%r15),%rdi
movq $0x0,0x38(%rsp)
movq $0x0,0x40(%rsp)
mov %rax,0x8(%rsp)
test %rdi,%rdi""")
    block("__unix_dgram_recvmsg",0x244,0x25c,f"""
mov %rdi,0x38(%rsp)
call {symbols['pid_vnr']:#x}
mov %eax,0x48(%rsp)
mov 0x8(%rsp),%rax
mov %rax,0x4c(%rsp)""")
    block("__unix_dgram_recvmsg",0x2b8,0x2c2,f"""
lea 0x38(%rsp),%rdx
call {symbols['scm_recv_unix']:#x}""")
    common = "__scm_recv_common.constprop.0"
    block("scm_recv_unix",0x29,0x2e,f"call {symbols[common]:#x}")
    block(common,0x5,0x10,"""push %r13
push %r12
mov %rsi,%r12
push %rbp
mov %rdx,%rbp""")
    block(common,0x36,0x3a,f"test $0x1,%al\njne {symbols[common]+0xae:#x}")
    block(common,0xb6,0x105,f"""
mov 0x14(%rdx),%esi
mov %rdi,%rbx
mov 0xd20(%rax),%rax
mov 0x90(%rax),%r13
mov 0x10(%rdx),%eax
mov %r13,%rdi
mov %eax,(%rsp)
call {symbols['from_kuid_munged']:#x}
mov 0x18(%rbp),%esi
mov %r13,%rdi
mov %eax,0x4(%rsp)
call {symbols['from_kgid_munged']:#x}
mov $0xc,%ecx
mov $0x2,%edx
mov %r12,%rdi
mov %rsp,%r8
mov $0x1,%esi
mov %eax,0x8(%rsp)
call {cmsg:#x}""")
    convert = symbols["ns_to_timespec64"]
    block("ns_to_timespec64",0x5,0x3f,f"""
push %rbp
mov %rdi,%rax
mov %rsp,%rbp
test %rdi,%rdi
jle {convert+0x3f:#x}
shr $0x9,%rax
mov %rdi,%rcx
movabs $0x44b82fa09b5a53,%rdx
mul %rdx
mov %rdx,%rax
shr $0xb,%rax
imul $0x3b9aca00,%rax,%rsi
sub %rsi,%rcx
mov %rcx,%rdx
pop %rbp
jmp {symbols['__x86_return_thunk']:#x}""")
    block("__sock_recv_timestamp",0x202,0x22a,f"""
mov %r9,0x8(%rsp)
call {symbols['ktime_get_with_offset']:#x}
mov $0x1,%r10d
mov 0x8(%rsp),%r9
andb $0xfc,0x81(%rbx)
mov %rax,0x20(%rbx)
mov %rax,%rdi
jmp {stamp+0x5b:#x}""")


def check(image, symbol_map, notes=None):
    binary = unpack(pinned(image, IMAGE))
    functions = {}
    for line in pinned(symbol_map, SYMBOLS).decode().splitlines():
        address, _, name, *_ = line.split()
        if name in ("unix_dgram_sendmsg", "ktime_get_with_offset", "skb_queue_tail", "_raw_spin_unlock",
                    "__unix_dgram_recvmsg", "__skb_try_recv_datagram", "__skb_try_recv_from_queue",
                    "_raw_spin_lock_irqsave", "_raw_spin_unlock_irqrestore", "__x86_return_thunk",
                    "skb_copy_datagram_iter","skb_free_datagram","mutex_lock","mutex_unlock",
                    "unix_dgram_recvmsg","unix_dgram_proto","__x86_indirect_thunk_rax",
                    "__sock_recv_timestamp","ns_to_timespec64","put_cmsg","pid_vnr","scm_recv_unix",
                    "__scm_recv_common.constprop.0","from_kuid_munged","from_kgid_munged"):
            functions[name] = int(address, 16)
    base = functions["unix_dgram_sendmsg"]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"vmlinux"
        exe.write_bytes(binary)
        elf_notes = subprocess.check_output(["readelf", "-n", exe], text=True)
        if f"Build ID: {BUILD_ID}" not in elf_notes or (notes and build_id(notes.read_bytes()) != BUILD_ID):
            raise ValueError("different kernel build identifier")
        rows = instructions(exe,base+0x47f,base+0x4dc)
        receive_path(exe,functions)
    # The flag is set and the datagram carries no descriptors on this path.
    expected = [
        "mov 0x60(%r8),%rax", "test $0x8,%ah", f"je {base+0x4ad:#x}",
        "xor %edi,%edi", "mov %r10,0x8(%rsp)", "mov %r8,(%rsp)",
        f"call {functions['ktime_get_with_offset']:#x}", "mov 0x8(%rsp),%r10",
        "mov (%rsp),%r8", "andb $0xfc,0x81(%r15)", "mov %rax,0x20(%r15)",
        "mov 0x38(%r15),%rdi", "test %rdi,%rdi", f"jne {base+0x5e3:#x}",
        "lea 0xa8(%r8),%rdi", "mov %r15,%rsi", "mov %r10,0x8(%rsp)", "mov %r8,(%rsp)",
        f"call {functions['skb_queue_tail']:#x}", "mov 0x8(%rsp),%rdi",
        f"call {functions['_raw_spin_unlock']:#x}",
    ]
    if rows != expected:
        raise ValueError("stamp, packet store, queue insertion or unlock path differed")
    print("Verified a 12-byte SCM_CREDENTIALS payload with receiver-mapped PID, UID and GID words")
    print("Verified ordinary nonempty head peek and emission of the stored nonzero packet stamp as SO_TIMESTAMPNS_NEW")
    print("Verified tail insertion and non-peeking head removal under the queue lock, and the copy-error disposal path")
    print("Verified the pinned kernel reads the realtime clock (selector zero) and stores its return in the packet before queue insertion")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("symbol_map", type=Path)
    parser.add_argument("--kernel-notes", type=Path)
    args = parser.parse_args()
    check(args.image, args.symbol_map, args.kernel_notes)
