"""Retired user instructions in the direct client's fixed 65-byte file read."""
import argparse
import re
import struct
from pathlib import Path

from check_cache import instructions
from check_dispatch_send import check_file_abi, check_cancel_returns
from check_genuine_frame import DIRECT_CLIENT
from check_refused_records import check_input_reader
from check_uniform_qualification import routine
from check_wipe import block
from check_sqrt import output
from compare_response_decoder import Image

MODES=("Single","Disabled","Exiting","Cancellable")


def verify_advance(exact):
    block(exact,0xa82a30,"test %rdx,%rdx\nje a82a9b\nmov %rbx,%rax\nsub %rdx,%rax\njb a82aa4\nadd %rdx,%r14\nmov %rax,%rbx\njmp a829f0")


def program(image):
    reader=routine(image,"19nitro_framed_client14read_preloaded","4File")
    exact=routine(image,"18default_read_exact","2fs4File","19nitro_framed_client")
    drop=routine(image,"9ZeroizingAhj41_","4Drop4drop","19nitro_framed_client")
    read=routine(image,"2fsNtB5_4File","4Read4read",kind="T")
    libc=instructions(image.path," __libc_read","t")
    errno=instructions(image.path," __errno_location","t")
    internal=instructions(image.path," __internal_syscall_cancel","t")
    arch=instructions(image.path," __syscall_cancel_arch","t")
    wrap=instructions(image.path," __syscall_cancel","t")
    get=instructions(image.path,"12os_functions16get_os_functions","T")
    put=instructions(image.path,"12os_functions13set_functions19set_functions_inner","T")
    assert [min(x) for x in (reader,exact,drop,read,libc,errno,internal,arch,wrap,get,put)]==[
        0xa77b30,0xa82990,0xa7e190,0xd5c580,0xde96a0,0xd6c3b0,0xdb4e60,0xdb8e60,0xdb4ee0,0xe32160,0xe35ae0]
    check_input_reader(image,reader,min(drop))
    block(reader,0xa77b3b,"xorps %xmm0,%xmm0\nmovaps %xmm0,0x30(%rsp)\nmovaps %xmm0,0x20(%rsp)\nmovaps %xmm0,0x10(%rsp)\nmovaps %xmm0,(%rsp)\nmovb $0x0,0x40(%rsp)")
    wipes=["movb $0x0,"+(f"{k:#x}" if k else "")+"(%rdi)" for k in range(65)]
    assert block(drop,min(drop),"\n".join(wipes+["ret"]))==drop[max(drop)][0]
    block(exact,0xa8299e,"""test %rdx,%rdx
je a82a87
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%r15
mov 0x429279(%rip),%r13
lea -0x9d4926(%rip),%r12
jmp a829f9""")
    block(exact,0xa829f0,"""test %rbx,%rbx
je a82a87
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *%r13
cmp $0x1,%rax
jne a82a30
mov %edx,%eax
and $0x3,%eax
movslq (%r12,%rax,4),%rax
add %r12,%rax
jmp *%rax""")
    verify_advance(exact)

    block(exact,0xa829c0,"""mov %r13,%r12
mov %rdx,%r13
shr $0x20,%r13
mov %rdx,%rbp
call *0x4291ed(%rip)
mov %r13d,%edi
mov %r12,%r13
lea -0x9d4948(%rip),%r12
call *0x10(%rax)
mov %rbp,%rdx
test %al,%al
je a82a89
xchg %ax,%ax""")
    block(exact,0xa82a87,"xor %edx,%edx\nmov %rdx,%rax")
    block(exact,0xa82a9b,"lea 0x3b72c6(%rip),%rdx\njmp a82a89")
    block(read,0xd5c587,"""mov (%rdi),%edi
call *0x14fad9(%rip)
mov %rax,%rbx
mov %rax,%rdx
cmp $0xffffffffffffffff,%rax
jne d5c5c2
call *0x14f32f(%rip)
movslq (%rax),%rdx
mov 0x14f32d(%rip),%rax
mov (%rax),%rax
lea 0x14860b(%rip),%rcx
cmp %rcx,%rax
jne d5c5d0
shl $0x20,%rdx
or $0x2,%rdx
xor %eax,%eax
cmp $0xffffffffffffffff,%rbx
sete %al""")
    block(read,0xd5c5d0,"lea 0x1485e9(%rip),%rdi\nmov %rdx,%r14\ncall *0x14f318(%rip)\nmov %r14,%rdx\njmp d5c5ba")
    block(get,min(get),"mov 0x79771(%rip),%rax\nmov (%rax),%rax\nret")
    block(put,min(put),"mov 0x75df1(%rip),%rax\nmov %rdi,(%rax)\nret")
    # The one possible error returned by File::read has tag 2. Resolve its
    # signed table displacement and the exact EINTR predicate in Rust's vtable.
    table=0xae098
    assert table+struct.unpack("<i",image.data(".rodata",table+8,4))[0]==0xa829c0
    predicate=image.slots[0xea4bc0+0x10]
    assert predicate==0xd578a0 and image.names[predicate].endswith("4unix14is_interrupted")
    assert image.data(".text",predicate,7)==bytes.fromhex("83ff040f94c0c3")
    symbols=output("nm","-n",image.path)
    assert re.search(r"^0*eb4a58 d __libc_single_threaded$",symbols,re.M)
    assert re.search(r"^0*eb5120 D .*12os_functions12OS_FUNCTIONS$",symbols,re.M)
    assert image.slots[0xeab8d8]==0xeb5120
    assert all(image.slots[cell]==target for cell,target in (
        (0xeabc30,min(read)),(0xeac068,min(libc)),(0xeab8d0,min(errno)),(0xeab8f8,min(put)),(0xeabbc0,min(get))))
    check_file_abi(image.path,min(libc),False,min(errno))
    check_cancel_returns(image.path)
    block(internal,min(internal)+4,"""mov %fs:0x10,%rbx
mov 0x308(%rbx),%eax
cmpb $0x0,0xffbde(%rip)
jne db4ec0
test $0x1,%al
jne db4ec0
test $0x10,%al
jne db4ec0""")
    block(arch,min(arch),"mov (%rdi),%eax\ntestb $0x8,(%rdi)\njne db4e00")
    merged={predicate:(predicate+3,"cmp $0x4,%edi"),predicate+3:(predicate+6,"sete %al"),predicate+6:(predicate+7,"ret")}
    for body in (reader,exact,drop,read,libc,errno,internal,arch,wrap,get,put):
        merged.update(body)
    return merged


def trace(image,code,returns,*,pending=False,frames=None,caller_return=None):
    """Replay classified returns, checking the exact cursor and length for each read."""
    pc=0xa77b30
    stack=[]
    left=65
    i=count=0
    while True:
        nxt,op=code[pc]
        if frames is not None:
            frames.append((pc,stack[-1] if stack else caller_return))
        count+=1
        raw,mode,install=returns[min(i,len(returns)-1)]
        if pc==0xa829f9 and i>=len(returns):
            raise ValueError("missing input syscall result")
        if pc in (0xdb4ec5,0xdb8e8c):
            if pending and i+1==len(returns):
                return count
            if not (raw<=left and raw>=-4095 and left>0):
                raise ValueError("invalid bounded Linux read")
            if install and raw>=0:
                raise ValueError("unexpected errno registration")
        if op=="ret":
            if not stack:
                if i!=len(returns):
                    raise ValueError("unused input syscall result")
                return count
            nxt=stack.pop()
        elif op.startswith("call "):
            stack.append(nxt)
            if op=="call *%r13":
                nxt=0xd5c580
            elif op=="call *0x10(%rax)":
                nxt=0xd578a0
            elif "*" in op:
                disp=re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",op)[1]
                nxt=image.slots[nxt+int(disp,16)]
            else:
                nxt=int(op.split()[1],16)
        elif op=="jmp *%rax":
            nxt=0xa829c0
        elif op.startswith("jmp "):
            nxt=int(op.split()[1],16)
        elif op.startswith("j"):
            conditions={
                0xa77b69:left==0,0xa829a1:False,0xa829f3:left==0,0xa82a09:raw>=0,
                0xa82a33:raw==0,0xa82a3b:raw>left,0xa829e8:raw!=-4,
                0xd5c599:raw>=0,0xd5c5b8:install,
                0xdb4e7a:mode=="Single",0xdb4e7e:mode=="Disabled",0xdb4e82:mode=="Exiting",
                0xdb8e65:False,0xdb4eb4:raw==-4,0xdb4ed6:True,0xdb4ef5:raw<0,
            }
            if conditions[pc]:
                nxt=int(op.split()[1],16)
        if pc==0xa82a3d:
            left-=raw
        if pc in (0xa82a43,0xa829ee,0xa82aa2) or pc==0xa829e8 and raw!=-4:
            i+=1
        pc=nxt


def check(image,*,bind=True):
    code=program(image)
    shifted=dict(code)
    shifted[0xa82a3d]=(code[0xa82a3d][0],"sub %rdx,%r14")
    try:
        verify_advance(shifted)
    except ValueError as exc:
        assert "sub %rdx,%r14" in str(exc)
    else:
        raise ValueError("accepted a read that moves the private buffer cursor backwards")
    def n(*rs):
        return trace(image,code,rs)
    common=(65,"Single",False)
    modes={}
    for mode in MODES:
        one=n((65,mode,False))
        short=n((1,mode,False),(64,"Single",False))-n(common)
        intr=n((-4,mode,False),common)-n(common)
        eof=n((0,mode,False))
        err=n((-5,mode,False))
        submitted=trace(image,code,[(65,mode,False)],pending=True)
        modes[mode]=(one,short,intr,eof,err,submitted)
        assert trace(image,code,[(23,mode,False),common],pending=True)==short+trace(image,code,[common],pending=True)
        assert n((23,mode,False),(0,"Single",False))==short+n((0,"Single",False))
        for size in range(1,65):
            assert n((size,mode,False),(65-size,"Single",False))==short+n(common)
        assert n((-4,mode,True),common)==n(common)+intr+8
        assert n((-5,mode,True))==err+8
    if bind:
        src=Path(__file__).with_name("preloaded_read_count.rs").read_text()
        rows={mode:tuple(map(int,values.split(","))) for mode,values in re.findall(
            r"Mode::(\w+)=>\(([0-9,]+)\)",src)}
        if modes!=rows or "pub const INSTALL:u64=8;" not in src:
            raise ValueError(f"read acquisition costs differ: {modes}")
    return modes


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    print(check(Image(parser.parse_args().client,DIRECT_CLIENT)))
