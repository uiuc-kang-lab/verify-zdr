"""Join the enrolled origin's pre-spawn publication with its guest pipe read and client fee."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct

from check_preloaded_single_thread import check as pre_read_mode
from check_preloaded_read_count import check as client_count, Image as Client, DIRECT_CLIENT
from check_recipient_completion_order import Routine, SERVICE_BOUND, output, require
from check_guest_sleep_remainder import enrolled_elf, text_symbol
from check_recipient_slot_count import Machine, STACK, END
from tempfile import TemporaryDirectory
from check_wipe import block
from check_cache import instructions

BASE = 0xffffffff81000000
KSYMS = {
    "read": (23943,"pipe_read"), "write": (23953,"pipe_write"),
    "from": (42621,"copy_page_from_iter"), "to": (42623,"copy_page_to_iter"),
    "release": (23967,"anon_pipe_buf_release"), "ret": (78520,"__x86_return_thunk"),
}
PIPE, RING, FILE, IOCB, ITER, PAGE = range(0x30000000,0x30006000,0x1000)


def origin(path):
    require(sha256(path.read_bytes()).hexdigest()==SERVICE_BOUND,"different origin")
    return origin_body(path)


def origin_body(path):
    routine = Routine(path,0x1a3460,0x13d1)
    call_spawn = 0x1a4409
    for pc, op, arg in [
        (0x1a3eb1,"call","*0x394819(%rip)"),  # earlier gate spawn
        (0x1a3f8d,"call","1a3300 "), (0x1a3f9a,"jne","1a3fb0 "),
        (0x1a3fb0,"mov","0x2d4(%rsp),%eax"), (0x1a3fb7,"mov","%eax,0x14(%rsp)"),
        (0x1a3fbb,"mov","0x2d8(%rsp),%eax"), (0x1a3fc2,"mov","%eax,0x1c(%rsp)"),
        (0x1a3fc6,"lea","0x1c(%rsp),%rdi"), (0x1a3fcb,"lea","0x14f(%rsp),%rsi"),
        (0x1a3fd3,"mov","$0x41,%edx"), (0x1a3fd8,"call","1a90e0 "),
        (0x1a3fdd,"test","%rax,%rax"), (0x1a3fe0,"je","1a3ff5 "),
        (0x1a3ff5,"mov","0x1c(%rsp),%edi"), (0x1a3ff9,"call","*0x3945c9(%rip)"),
        (0x1a4300,"mov","0x14(%rsp),%edx"), (0x1a42fb,"mov","$0x3,%esi"),
        (0x1a4304,"call","*0x39415e(%rip)"), (call_spawn,"call","*0x3942c1(%rip)"),
    ]:
        routine.instruction(pc-routine.entry,op,arg)
        require(not routine.reaches(routine.entry,call_spawn,pc), "publication does not dominate spawn")
    require(routine.reaches(routine.entry,call_spawn) and not routine.reaches(0x1a3fe2,call_spawn),
            "write failure can reach client spawn")
    require(not any("0x14(%rsp)" in args and args.endswith("0x14(%rsp)") for pc,(_,args)
                    in routine.code.items() if 0x1a3fb7<pc<0x1a4300),"saved read descriptor changed")
    pipe = Routine(path,0x1a3300,0x9e)
    for offset,op,arg in [(0x12,"mov","$0x80000,%esi"),(0x17,"call","*0x395343(%rip)"),
                          (0x53,"mov","(%rsp),%eax"),(0x5b,"mov","0x4(%rsp),%ecx"),
                          (0x64,"mov","%eax,0x4(%rbx)"),(0x67,"mov","%ecx,0x8(%rbx)")]:
        pipe.instruction(offset,op,arg)
    relocs = output("readelf","-Wr",path)
    names = output("nm","-nC",path)
    for slot,addr,symbol in [(0x538468,0x49f750,"<std::sys::process::unix::common::Command>::stdin"),
                             (0x5386d0,0x4a37b0,"<std::process::Command>::spawn")]:
        require(re.search(f"^{slot:016x} +[0-9a-f]+ R_X86_64_RELATIVE +{addr:x}$",relocs,re.M)
                and f"{addr:016x} T {symbol}\n" in names,"different stdio/spawn call")
    for slot,symbol in [(0x5385c8,"close"),(0x538660,"pipe2")]:
        require(re.search(f"^{slot:016x} .* R_X86_64_GLOB_DAT .* {symbol}@",relocs,re.M),
                "different libc import")
    require("00000000001a90e0 t <std::fs::File as core::io::write::Write>::write_all" in names,
            "different writer")


class KernelText:
    def __init__(self, elf):
        self.elf = elf

    def __getitem__(self, key):
        start = key.start-BASE+0x200000
        return self.elf[start:start+key.stop-key.start]


def pipe_execution(elf, copied=65, ring_pages=16):
    sym = {key:text_symbol(elf,*index) for key,index in KSYMS.items()}
    raw = KernelText(elf)
    fops = 0xffffffff81e24460
    ops = 0xffffffff81e24600
    require(struct.unpack("<QQ",raw[fops+32:fops+48])==(sym["read"],sym["write"]) and
            struct.unpack("<QQ",raw[ops:ops+16])==(0,sym["release"]), "different pipe operation table")
    create = text_symbol(elf,23989,"create_pipe_files")
    for pc,code in [(0x76,"48c783680100006044e281"),(0xe1,"49c7c06044e281"),
                    (0x116,"48c7c26044e281")]:
        expected = bytes.fromhex(code)
        require(raw[create+pc:create+pc+len(expected)]==expected,"different pipe file operations")
    m = Machine(raw)
    m.put(IOCB,8,FILE)
    m.put(FILE+0xc8,8,PIPE)
    m.put(PIPE+0x64,4,1)  # readers
    m.put(PIPE+0x68,4,1)  # writers
    m.put(PIPE+0x58,4,ring_pages)
    m.put(PIPE+0x5c,4,ring_pages)
    m.put(PIPE+0x98,8,RING)
    m.put(ops,8,0)
    m.put(ops+8,8,sym["release"])
    def word(addr,width):
        return m.fixed(m.mem(addr,width))
    def enter(which):
        m.setreg("rsp",STACK)
        m.put(STACK,8,END)
        m.setreg("rdi",IOCB)
        m.setreg("rsi",ITER)
        m.put(ITER+0x18,8,65)
        return sym[which]
    # Only returning lock, wake, notification and atime helpers encountered
    # on this fresh anonymous pipe. No interruptible wait is admitted.
    returning = {0xffffffff81a34090,0xffffffff81a38df0,0xffffffff81a38eb0,0xffffffff81a33a20,
                 0xffffffff812fd6a0,0xffffffff8130c290,0xffffffff810e46d0}
    for writing in (True,False):
        pc = enter("write" if writing else "read")
        copies = 0
        for _ in range(350):
            if writing and pc==0xffffffff812eff1a:
                require(word(PIPE+0x50,4)==1 and word(PIPE+0x54,4)==0 and
                        word(RING+8,4)==0 and word(RING+12,4)==65 and word(RING+16,8)==ops
                        and word(RING+24,4)==16 and word(RING,8)==PAGE
                        and word(m.get("rbp")-0x70,8)==65 and copies==1,"wrong one-buffer publication")
                m.put(PIPE+0x68,4,0)
                break
            if not writing and pc==sym["ret"]:
                require(m.get("rax")== (65 if copied==65 else (1<<64)-14)
                        and word(m.get("rsp"),8)==END and copies==1,"different guest pipe read result")
                break
            if pc in returning:
                pc = m.ret()
            elif pc==0xffffffff8129f210:  # ordinary fresh page allocation succeeds
                pc = m.ret()
                m.setreg("rax",PAGE)
            elif pc in (sym["from"],sym["to"]):
                require((pc==sym["from"])==writing and m.get("rdi")==PAGE and m.get("rsi")==0 and
                        m.get("rdx")== (4096 if writing else 65) and m.get("rcx")==ITER and
                        word(ITER+0x18,8)==65,"unexpected copy extent")
                n = 65 if writing else copied
                m.put(ITER+0x18,8,65-n)
                pc = m.ret()
                m.setreg("rax",n)
                copies += 1
            elif pc==0xffffffff81a39640:  # __x86_indirect_thunk_rax
                require(not writing and m.get("rax")==sym["release"] and m.get("rdi")==PIPE
                        and m.get("rsi")==RING,"unexpected pipe callback")
                pc = m.ret()
            else:
                require((sym["write"] <= pc < sym["write"]+0x700 if writing else
                         sym["read"] <= pc < sym["read"]+0x460),f"unreviewed destination {pc:#x}")
                pc = m.step(pc)
        else:
            raise ValueError("pipe execution exceeded bound")


def check(parent,client,kernel):
    origin(parent)
    elf = enrolled_elf(kernel)
    pipe_execution(elf)
    for ring_pages in (1,2,4,8):
        pipe_execution(elf,ring_pages=ring_pages)
    for copied in range(65):
        pipe_execution(elf,copied)
    image = Client(client,DIRECT_CLIENT)
    caller = instructions(client,"19nitro_framed_client15genuine_request","t")
    block(caller,0xa79336,"movl $0x0,0x1c(%rsp)\nlea 0x30(%rsp),%rdi\nlea 0x1c(%rsp),%rsi\ncall *0x4325c2(%rip)")
    block(caller,0xa79373,"mov 0x34(%rsp),%eax\nmov %eax,0x14(%rsp)\nlea 0x138(%rsp),%rdi\nlea 0x14(%rsp),%rsi\ncall a77b30")
    require("try_clone_to_owned" in image.names[image.slots[0xeab910]] and
            "read_preloaded" in image.names[0xa77b30],"different client stdin acquisition")
    fees = client_count(image)
    # Bypass the outer pins so each inner binding must reject its mutation.
    with TemporaryDirectory() as tmp:
        raw = parent.read_bytes()
        original = bytes.fromhex("ba41000000")
        # Resolve the PIE's text segment rather than assuming VA == file offset.
        section = re.search(r"^\s*\d+ \.text\s+\w+\s+(\w+)\s+\w+\s+(\w+)\s+",
                            output("objdump","-h",parent),re.M)
        base,offset = (int(field,16) for field in section.groups())
        pos = 0x1a3fd3-base+offset
        require(raw[pos:pos+5]==original,"different write demand")
        changed = Path(tmp)/"origin"
        changed.write_bytes(raw[:pos+1]+bytes([64])+raw[pos+2:])
        try:
            origin_body(changed)
        except ValueError:
            pass
        else:
            raise ValueError("accepted 64-byte enqueue")
    pos = 0xffffffff812ef6dd-BASE+0x200000
    require(elf[pos:pos+3]==bytes.fromhex("4d01ec"),"different read accumulation")
    changed = elf[:pos]+bytes.fromhex("4d29ec")+elf[pos+3:]
    try:
        pipe_execution(changed)
    except ValueError:
        pass
    else:
        raise ValueError("accepted reversed kernel read accounting")
    mode = pre_read_mode(client)
    return {"positive_bytes":[65], "cancellation_mode":mode, "read_preloaded_instructions":fees[mode][0]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("parent","client","kernel"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.parent,args.client,args.kernel),indent=2))
