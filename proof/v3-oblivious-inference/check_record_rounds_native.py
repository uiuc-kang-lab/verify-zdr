"""Audit the public phase order in the standalone record-wide BPE fixture."""
from pathlib import Path
import sys

from check_cache import instructions
from check_composition_native import transfers
from check_wipe import block


def check(binary):
    def code(suffix):
        return instructions(binary, suffix, "t")

    run = code("25check_record_piece_merges3run")
    get = code("9PairTable3get")
    pair = code("10bpe_tables4pair")
    choose = code("19record_piece_merges10choose_row")
    compact = code("19record_piece_merges7compact")
    gather = code("19record_piece_merges6gather")
    r = min(run)
    block(get, min(get), f"mov $0x24f5b,%ecx\nxor %edx,%edx\njmp {min(pair):x}")
    call = lambda body: f"call {min(body):x}"
    assert transfers(run, r+0x84c, r+0xac6) == [
        call(get), f"jne {r+0x870:x}",
        call(choose), call(compact), call(gather), call(gather), call(gather), call(get), call(get),
        f"jne {r+0x980:x}", f"jne {r+0x8d0:x}",
    ]
    block(run,r+0x857,"mov $0x1,%r14d")
    block(run,r+0x8ac,f"cmp $0x106,%r14\njne {r+0x870:x}\nxor %eax,%eax")
    block(run,r+0xaa5,f"cmp $0x105,%rdx\njne {r+0x980:x}")
    block(run,r+0xab7,f"inc %rax\ncmp $0x104,%rax\njne {r+0x8d0:x}")
    for body, back, compare, reg, count in ((choose,0x30,0x84,"r11",261),
            (compact,0x30,0x98,"r10",261),(gather,0x10,0x36,"rdx",262)):
        base=min(body)
        assert transfers(body,base,max(body)+1)==[f"jne {base+back:x}","ret"]
        block(body,base+compare,f"cmp ${count:#x},%{reg}\njne {base+back:x}")


if __name__=="__main__":
    check(Path(sys.argv[1]))
