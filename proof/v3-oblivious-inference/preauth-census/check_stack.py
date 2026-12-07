"""Check the census's CPU/stack cut at the actual optimized client's first read."""
import argparse
import re
import sys
from hashlib import sha256
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check_genuine_request_count import require
from check_genuine_frame import DIRECT_CLIENT
from check_recipient_slot_count import Image, machine, STACK, STATE


def check(client):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different client")
    m=machine(image,0xa77b30,0xde9700)
    m.put(STACK,8,0xa7938d)
    m.put(STATE+0x100,4,6)
    m.setreg("rdi",STATE)
    m.setreg("rsi",STATE+0x100)
    for cell in (0xeabc30,0xeac068):
        m.put(cell,8,image.relative[cell])
    m.put(0xeb4a58,1,1)
    pc=0xa77b30
    for _ in range(160):
        if pc==0xdb4ec5: break
        require(0xa77b30<=pc<0xde9700,"unexpected pre-syscall destination")
        pc=m.step(pc)
    require(pc==0xdb4ec5 and image.load(pc,2,5)==bytes.fromhex("0f05") and
            m.get("rax")==0 and m.get("rdi")==6 and m.get("rdx")==65,"not a read of 65")
    rsp=m.get("rsp")
    src=Path(__file__).with_name("probe.c").read_text()
    table=re.search(r'chain\[\]=\{([^;]+)\};',src)[1]
    pairs=[(int(off),int(address,16)) for off,address in re.findall(r'\{(\d+),(0x\w+)\}',table)]
    expected=[0xdb4eed,0xde96b6,0xd5c58f,0xa82a05,0xa77b66,0xa7938d]
    require([addr for off,addr in pairs]==expected and
            all(m.fixed(m.mem(rsp+off,8))==addr for off,addr in pairs),"different saved return chain")
    require('info->instruction_pointer!=s->base+0xdb4ec7' in src and
            'a[1]!=info->stack_pointer+192' in src and m.get("rsi")==rsp+192,"different syscall cut")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("client",type=Path)
    check(ap.parse_args().client)
    print("Verified read(65) at the six-frame syscall cut")
