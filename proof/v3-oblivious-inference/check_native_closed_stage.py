"""Check the native staging instructions, including every retry and failure edge."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

from native_closed_stage import IMAGE, PIN


def instructions(binary, name):
    text = subprocess.check_output(["objdump","-d","-Mintel","--no-show-raw-insn",
                                    f"--disassemble={name}",binary],text=True)
    parsed = [(int(pc,16),op.strip()) for pc,op in
              re.findall(r"^\s*([a-f0-9]+):\s*([^\n]+)",text,re.M)]
    index = {pc:i for i,(pc,_) in enumerate(parsed)}
    result = []
    for _, line in parsed:
        line = " ".join(line.split())
        branch = re.fullmatch(r"(j\w+) ([a-f0-9]+) <[^>]+>",line)
        if branch:
            destination = int(branch[2],16)
            if destination not in index:
                raise ValueError("native stage branches outside the reviewed function")
            line = f"{branch[1]} @{index[destination]}"
        result.append(line)
    return result


READ = """mov r8,rsi
mov edx,0x401
xor eax,eax
syscall
cmp rax,0xfffffffffffffffc
je @2
test rax,rax
js @21
mov QWORD PTR [r8+0x408],rax
lea rsi,[r8+0x401]
mov edx,0x1
xor eax,eax
syscall
cmp rax,0xfffffffffffffffc
je @11
test rax,rax
jne @21
cmp QWORD PTR [r8+0x408],0x400
ja @21
xor eax,eax
ret
mov eax,0xffffffff
ret"""
GATE = """xor eax,eax
cmp QWORD PTR [rdi+0x408],0x0
setne al
xor esi,0x1
and eax,esi
ret"""
WRITE = """mov rdx,QWORD PTR [rsi+0x408]
mov eax,0x1
syscall
cmp rax,0xfffffffffffffffc
je @1
cmp rax,rdx
setne al
movzx eax,al
ret"""


def check(binary=IMAGE):
    from check_native_stage_ffi import check_source
    check_source()
    counts = {}
    blocks = {}
    for name,reviewed in (("stage_read",READ),("stage_forbidden",GATE),("stage_write",WRITE)):
        code = instructions(binary,name)
        if code != reviewed.splitlines():
            raise ValueError(f"different {name} instruction or control edge")
        blocks[name] = code
        counts[name] = code.index("ret") + 1
    if hashlib.sha256(binary.read_bytes()).hexdigest() != PIN:
        raise ValueError("different enrolled native stage ELF")
    read, write = blocks["stage_read"], blocks["stage_write"]
    data, eof = [pc+1 for pc,op in enumerate(read) if op=="syscall"]
    trap = write.index("syscall")+1
    retry_lengths = []
    for code in (read,write):
        for pc,op in enumerate(code):
            if op.startswith("je @"):
                retry_lengths.append(pc+1-int(op[4:]))
    if len(set(retry_lengths))!=1:
        raise ValueError("native stage retries differ across the three syscalls")
    source = IMAGE.with_name("native_stage_count.rs").read_text()
    constants = dict(READ_NORMAL=counts["stage_read"], GATE=counts["stage_forbidden"],
                     WRITE=counts["stage_write"], RETRY=retry_lengths[0], DATA_TRAP=data,
                     EOF_TRAP=eof, WRITE_TRAP=trap)
    for name,value in constants.items():
        if re.search(rf"^pub const {name}:u64={value};$",source,re.M) is None:
            raise ValueError(f"native stage proof disagrees with ELF for {name}")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",nargs="?",type=Path,default=IMAGE)
    print(check(parser.parse_args().image))
