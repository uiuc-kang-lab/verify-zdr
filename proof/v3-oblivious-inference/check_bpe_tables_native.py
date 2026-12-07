"""Check the bounded BPE table traversals, padded rounds and request controls."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from check_bpe_workspace import check as check_workspace, check_initialization, fixed_budget, paired_budget, paired_instruction_counts
from check_byte_tokenizer_native import check_tokens
from check_cache import instructions
from check_composition_native import addresses, transfers
from check_decomposition_native import check_borrowed_scan, check_pack, compare_encoder
from check_combining_native import check_decomposition_capacity
from check_fixed_order_native import check as check_order
from check_fixed_suffix import check_validation
from check_wipe import block
from compare_response_decoder import Image, digest
from mailbox_shadow import public_hello_request
from trusted_mailbox_epoch import PAIRED_BPE_CLIENT, PAIRED_BPE_ENCODER, FIXED_INIT_CLIENT, FIXED_INIT_ENCODER, PAD_REJECTIONS_CLIENT, PAD_REJECTIONS_ENCODER

CLIENT = "aab9961be234c37e3d705e3aa9de4be4dd52496bfc1dea14712d55b9d49f6a8b"
HELPER = "cb257fc8fbdeb7d43f15fbebc8173722bd2b466b792b0bd1f2730727ff766884"
MERGE_DIGEST = "e3dcb6e4e7a417785a096e08010417b871e0d610b7996545fab5326fb8095750"


def table(image, body, offset, size, checksum):
    end, asm = body[min(body)+offset]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%[a-z0-9]+",asm)
    assert digest(image.data(".rodata",end+int(disp[1],16),size))==checksum


def check_tables(image, code, *, paired):
    byte = code("10bpe_tables10byte_token")
    pair = code("10bpe_tables4pair")
    b, p = min(byte), min(pair)
    table(image,byte,9,1024,"686aa5b5be47b58e8b4eee7a5632994d9e3dd851c3f69b7ddfabc39e19aa755a")
    assert transfers(byte,b,max(byte)+1)==[f"jne {b+0x20:x}","ret"]
    block(byte,b+0x33,f"""mov (%rdi,%rdx,1),%eax
xor %r8d,%eax
and -0x8(%rsp),%eax
xor %r8d,%eax
add $0x4,%rdi
cmp $0x400,%rdi
jne {b+0x20:x}""")
    if paired:
        # Specialized table base. This build visits the two keys before
        # descending and reads rank/token on the way back up.
        for offset in (0x41,0xce):
            table(image,pair,offset,2422192,MERGE_DIGEST)
        assert transfers(pair,p,p+0x103)==[f"jne {p+0x22:x}", f"jmp {p+0xf4:x}", f"jae {p+0x103:x}",
                                           f"call {p:x}", f"call {p:x}", "ret"]
        block(pair,p+0xe,f"mov %rcx,%r15\nsub %rdx,%r15\njne {p+0x22:x}")
        block(pair,p+0x22,f"""mov %rcx,0x10(%rsp)
shr $1,%r15
add %rdx,%r15
mov %r15,%rbx
shl $0x4,%rbx
cmp $0x24f5b0,%rbx
jae {p+0x103:x}""")
        indexed=[asm for pc,(_,asm) in pair.items() if pc<p+0x103 and "(%rbx," in asm]
        assert indexed==["mov (%rbx,%rax,1),%ecx","mov 0x4(%rbx,%rax,1),%eax",
                         "mov 0x8(%rbx,%rdx,1),%eax","mov 0xc(%rbx,%rdx,1),%edx"]
        block(pair,p+0x5d,f"mov %r15,%rcx\ncall {p:x}")
        block(pair,p+0x6a,f"inc %r15\nmov %r13d,%edi\nmov %r12d,%esi\nmov %r15,%rdx\nmov 0x10(%rsp),%rcx\ncall {p:x}")
    else:
        assert transfers(pair,p,p+0x11a)==[f"jne {p+0x22:x}",f"jmp {p+0x10b:x}",f"jae {p+0x11a:x}",
                                          f"call {p:x}",f"call {p:x}","ret"]
        block(pair,p+0xe,f"mov %r8,%r14\nsub %rcx,%r14\njne {p+0x22:x}")
        block(pair,p+0x27,f"""shr $1,%r14
add %rcx,%r14
mov %r14,%rax
shl $0x4,%rax
cmp $0x24f5b0,%rax
jae {p+0x11a:x}""")
        indexed = [a for a in addresses(pair,p,p+0x11a) if "," in a]
        assert indexed==["%rdi,%rax,1"]*4
        row_reads=[asm for addr,(_,asm) in pair.items() if addr<p+0x11a and "(%rdi,%rax,1)" in asm]
        assert row_reads==["mov (%rdi,%rax,1),%r8d","mov 0x4(%rdi,%rax,1),%r8d",
                           "mov 0x8(%rdi,%rax,1),%r8d","mov 0xc(%rdi,%rax,1),%eax"]
        block(pair,p+0x6e,f"mov %r14,%r8\ncall {p:x}")
        block(pair,p+0x7a,f"""inc %r14
mov %r13,%rdi
mov %r15d,%esi
mov %r12d,%edx
mov %r14,%rcx
mov 0x20(%rsp),%r8
call {p:x}""")

    return byte, pair


def check(path, checksum, *, record=False, pad_rejections=False, fixed=False, paired=False):
    image = Image(path, checksum)

    def code(suffix):
        name, = [n for n in image.functions if re.search(suffix+r"(?:\.llvm\.[0-9]+)?$",n)]
        return instructions(path, name, image.functions[name])

    byte, pair = check_tables(image, code, paired=paired)
    b, p = min(byte), min(pair)
    init = code("11bounded_bpe7prepare" if record else "13bpe_neighbors4init")
    choose, update, compact, neighbors, write = (
        code("13bpe_neighbors"+suffix) for suffix in
        ("6choose","6update","7compact","9neighbors","12write_result"))
    for body,offset in [(init,0x55 if record else 0x3e),(update,0x63),(update,0x8a)]:
        if not paired:
            table(image,body,offset,2422192,MERGE_DIGEST)
    u = min(update)
    assert transfers(update,u,max(update)+1)==[f"call {min(neighbors):x}", f"call {p:x}",
                                               f"call {p:x}", f"jne {u+(0xc0 if paired else 0xd0):x}","ret"]
    for body in (init,update):
        roots = [pc for pc,(_,asm) in body.items() if asm==f"call {p:x}"]
        for pc in roots:
            previous = [asm for addr,(_,asm) in body.items() if addr<pc][-6:]
            hi,lo=("%ecx","%edx") if paired else ("%r8d","%ecx")
            assert f"mov $0x24f5b,{hi}" in previous and f"xor {lo},{lo}" in previous
    for body,offset in [(choose,0x20),(neighbors,0x30),(write,0x40)]:
        branches = transfers(body,min(body),max(body)+1)
        if body is neighbors:
            assert branches==[f"je {min(body)+0x79:x}",f"jne {min(body)+offset:x}","ret","ret"]
        elif body is write:
            assert branches==[f"je {min(body)+0x7b:x}",f"jne {min(body)+offset:x}","ret"]
        else:
            assert branches==[f"jne {min(body)+offset:x}","ret"]
    c = min(compact)
    assert transfers(compact,c,c+0xb7)==[f"je {c+0xaa:x}",f"je {c+0xb7:x}",f"jne {c+0x40:x}","ret"]

    driver = code("13byte_emission15encode_composed" if fixed and not paired else "14byte_tokenizer6encode")
    e = min(driver)
    if record:
        check_pack(path, code("13ordered_batch9formatted"), check_borrowed_scan(image), True)
        if pad_rejections:
            check_order(path, checksum, check_validation, code("13ordered_batch9formatted"))
            check_padded_read(image, code, paired=paired)
            check_initialization(init, code("11bounded_bpe6gather"), None if fixed else code("11bounded_bpe3bpe"), byte, pair, paired=paired)
            check_workspace(code("11bounded_bpe4step"), choose, neighbors, update, compact, paired=paired)
        else:
            check_order(path, checksum)
            check_read(code)
        check_record(code, init, byte, pair, choose, update, compact, driver, pad_rejections, fixed, paired)
        if paired:
            from check_fixed_piece_native import check as check_piece, piece_instruction_count
            check_piece(path, checksum)
            assert piece_instruction_count(image, code) == 97_990
            counts = paired_instruction_counts(code)
            assert counts == (3_897_583_030, 30_025_167), counts
        return
    block(driver,e+0x350,f"movzbl (%r14,%rbx,1),%edi\ncall {b:x}")
    block(driver,e+0x37a,f"call {min(init):x}")
    block(driver,e+0x38f,"mov 0x70(%rsp),%r12\nlea -0x1(%r12),%rbx")
    assert transfers(driver,e+0x3a0,e+0x439)==[f"call {min(choose):x}",f"call {u:x}",
                                               f"call {c:x}",f"jne {e+0x3a0:x}"]
    block(driver,e+0x42d,f"sub %r15,%r12\ndec %rbx\njne {e+0x3a0:x}")
    assert transfers(driver,e,max(driver)+1).count(f"call {min(write):x}")==2


def check_read(code):
    k = min(code("15encode_selected"))
    read = code("9v3_prompt12prepare_read")
    r = min(read)
    block(read,r+0x160,f"je {r+0x1f3:x}")
    block(read,r+0x1b0,f"""mov %rbp,0x38(%rsp)
mov %r12,0x40(%rsp)
movq $0x1,0x30(%rsp)
lea 0x30(%rsp),%rsi
mov $0x105,%ecx
mov $0x105,%r9d
mov %r14,%rdi
mov %r15,%rdx
lea 0x154(%rsp),%r8
push $0x105
push %r13
call {k:x}""")
    assert transfers(read,r+0x1f3,max(read)+1)==["ret"]


def indirect_target(image, instruction):
    end,asm=instruction
    disp=re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",asm)
    return image.slots.get(end+int(disp[1],16)) if disp else None


def check_padded_read(image, code, *, paired=False):
    read = code("9v3_prompt12prepare_read")
    wrapper = code("9v3_prompt19prepare_padded_read")
    select = code("17rejection_padding6select")
    finish = code("17rejection_padding6finish")
    r,w,s,f = map(min,(read,wrapper,select,finish))
    # The outer size guard precedes validation. Both bounded outcomes go
    # through the selected length, the same encoder and the ID mask.
    block(wrapper,w+0xf,f"cmp $0x40,%rdx\njbe {w+0x20:x}")
    pc = block(wrapper,w+0x20,f"""mov %rsi,%rdi
mov %rsi,%r14
mov %rdx,%rsi
mov %rcx,%r15
call {s:x}
mov %edx,%ebp
mov %rsp,%r12
mov %r12,%rdi
mov %r14,%rsi
mov %rax,%rdx
mov %r15,%rcx""")
    end,_ = wrapper[pc]
    assert indirect_target(image,wrapper[pc])==r
    block(wrapper,end,f"""movzbl %bpl,%edx
and $0x1,%edx
mov %rbx,%rdi
mov %r15,%rsi
mov %r12,%rcx
call {f:x}""")
    assert transfers(select,s,max(select)+1)==[f"jb {s+0x30:x}","ret"]
    block(select,s+0x124,"xor %eax,%eax\ntest %dl,%dl\ncmovne -0x10(%rsp),%rax")
    reject=f+(0x511 if paired else 0x51b)
    mask="%eax" if paired else "%r8d"
    assert transfers(finish,f,max(finish)+1)==[f"je {reject:x}","ret","ret"]
    start=block(finish,f,f"""mov %edx,%eax
neg %eax
mov %eax,-0x4(%rsp)
lea -0x4(%rsp),%rax
mov -0x4(%rsp),{mask}
movd {mask},%xmm0
pshufd $0x0,%xmm0,%xmm0""")
    vectors={}
    stores,words=[],[]
    for pc,(_,asm) in finish.items():
        if not start<=pc<f+(0x506 if paired else 0x510) or asm=="mov %rdi,%rax":
            continue
        if asm.startswith("pand %xmm0,"):
            reg=asm.split(",")[1]
            offset,masked=vectors[reg]
            assert not masked
            vectors[reg]=(offset,True)
            continue
        address=re.search(r"(0x[0-9a-f]+)?\(%rsi\)",asm)
        assert address is not None
        offset=int(address[1] or "0",16)
        if asm.startswith(f"and {mask},"):
            words.append(offset)
            continue
        assert asm.startswith("movdqu ")
        src,dst=asm.removeprefix("movdqu ").split(",")
        if dst==address[0]:
            assert vectors.pop(src)==(offset,True)
            stores.append(offset)
        else:
            assert src==address[0] and dst not in vectors and dst!="%xmm0"
            vectors[dst]=(offset,False)
    assert not vectors and stores==list(range(0,1024,16)) and words==list(range(1024,1044,4))
    block(finish,reject,f"movw $0x301,(%{'rdi' if paired else 'rax'})\nret")
    block(read,r+0x3d,f"mov 0x18(%rsp),%r13\ntest %r13,%r13\nje {r+0xb4:x}")
    block(read,r+0x77,f"""mov %r13,0x8(%rsp)
mov %rbp,0x10(%rsp)
movq $0x1,(%rsp)
mov %rsp,%rsi
mov $0x105,%ecx
mov $0x105,%r9d
mov %rbx,%rdi
mov %r14,%rdx
lea 0x18(%rsp),%r8
push $0x105
push %r12
call {min(code("15encode_selected")):x}""")

    shared=any(name.endswith("12nitro_client13cover_request") for name in image.names.values())
    callers=("12nitro_client13cover_request","12nitro_client15genuine_request") if shared else ("14mailbox_encode4main",)
    for name in callers:
        body=instructions(image.path,name,"t")
        pc,=[pc for pc,instr in body.items() if indirect_target(image,instr)==w]
        if name.endswith("13cover_request"):
            base=min(body)
            end,lea=body[base+0x12c]
            disp=re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",lea)
            assert image.data(".rodata",end+int(disp[1],16),1)==b"P"
            request=block(body,end,"lea 0x10(%rsp),%rdi\nmov $0x1,%edx")
            assert "9write_all" in image.names[int(body[request][1].split()[1],16)]
            block(body,body[request][0],f"test %rax,%rax\nje {base+0x180:x}")
            assert request<pc
            receive=block(body,body[pc][0],"lea 0x10(%rsp),%rdi\nlea 0xf(%rsp),%rsi\nmov $0x1,%edx")
            assert "18default_read_exact" in image.names[int(body[receive][1].split()[1],16)]
            block(body,body[receive][0],f"test %rax,%rax\nje {base+0x33c:x}")
            uses=[addr for addr,(_,asm) in body.items() if "0xf(%rsp)" in asm]
            assert uses==[base+0x180,base+0x2f2,base+0x33c]
            block(body,base+0x33c,f"""cmpb $0x1,0xf(%rsp)
mov 0x18(%rsp),%rbp
jne {base+0x361:x}
cmpb $0x0,0x30(%rsp)
je {base+0x46a:x}""")


def check_record(code, prep, byte, pair, choose, update, compact, driver, padded, fixed, paired):
    step = code("11bounded_bpe4step")
    finish = code("11bounded_bpe6finish")
    gather = code("11bounded_bpe6gather")
    join = code("13byte_emission15encode_composed")
    q,s,f,g,j,e = map(min,(prep,step,finish,gather,join,driver))
    ordered = code("13ordered_batch9formatted")
    compose = code("17fixed_composition7bounded")
    select = code("15encode_selected")
    o, k = min(ordered), min(select)
    # Success carries the ordered length with tag zero. The only ordinary
    # error is an insertion overflow or a count above the caller capacity.
    if padded and not paired:
        block(ordered,o+0x2ca,f"""cmp %r8,%r14
seta %al
or %al,%r15b
test $0x1,%r15b
je {o+0x2e6:x}
mov 0x10(%rsp),%rcx
movb $0x0,0x1(%rcx)
mov $0x1,%al
jmp {o+0x2f1:x}
mov 0x10(%rsp),%rcx
mov %r14,0x8(%rcx)
xor %eax,%eax
mov %al,(%rcx)""")
    else:
        block(ordered,o+0x2ca,f"""cmp %r8,%rbp
seta %al
or %al,%r12b
test $0x1,%r12b
mov 0x20(%rsp),%rbx
je {o+0x2e6:x}
movb $0x0,0x1(%rbx)
mov $0x1,%al
jmp {o+0x2ec:x}
mov %rbp,0x8(%rbx)
xor %eax,%eax
mov %al,(%rbx)""")
    block(select,k+0x5f,f"""cmp $0xa5,%rbp
setae %al
cmp $0x105,%r14
sete %cl
test %cl,%al
mov 0x40(%rsp),%rbx
je {k+0xe8:x}
lea 0x28(%rsp),%rdi
mov %rbx,%rcx
mov %rbp,%r8
call {o:x}
cmpb $0x1,0x28(%rsp)
jne {k+0x47e:x}""")
    block(select,k+0x47e,f"""mov 0x30(%rsp),%rdx
mov %rbx,%rdi
mov %rbp,%rsi
call {min(compose):x}
mov %r15,0x8(%rsp)
mov 0x50(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0xd0(%rsp),%r8
call {j:x}""")
    if not paired:
        block(prep,q+0x18,"xor %r13d,%r13d")
        block(prep,q+0x25,f"""movzbl (%r15,%r13,1),%edi
call {min(byte):x}
mov %eax,-0x8(%r12)
movq $0x0,-0x4(%r12)
inc %r13
add $0xc,%r12
cmp $0x105,%r13
jne {q+0x20:x}""")
        block(prep,q+0x4f,"mov $0xc,%r15d")
        block(prep,q+0x71,f"""call {min(pair):x}
mov %eax,-0x8(%rbx,%r15,1)
mov %edx,-0x4(%rbx,%r15,1)
add $0xc,%r15
mov %ebp,%esi
cmp $0xc3c,%r15
jne {q+0x60:x}""")
    assert transfers(gather,g,max(gather)+1)==[f"jne {g+0x20:x}","ret"]
    assert transfers(step,s,max(step)+1)==[f"call {min(x):x}" for x in (choose,update,compact)]+["ret"]
    block(gather,g+0x6b,f"inc %r8\nadd $0xc,%rsi\ncmp $0x105,%r8\njne {g+0x20:x}")
    block(step,s+0xe,"mov %r8,0x20(%rsp)")
    block(step,s+0x92,"mov 0x20(%rsp),%rax\ndecq (%rax)")
    if paired:
        paired_budget(code,join,driver,q,s,f,g)
        return
    block(finish,f+0x20,f"""mov $0x1,%ecx
mov %r12,%rdi
mov %r15,%rsi
mov %r14,%rdx
mov %rbx,%r8
call {s:x}
cmpq $0x0,(%rbx)
jne {f+0x20:x}""")
    assert transfers(finish,f,max(finish)+1)==[f"je {f+0x47:x}",f"call {s:x}",f"jne {f+0x20:x}","ret"]
    # Both result tags converge on the same bounded encoder path. A failed
    # emission supplies zero as the logical length.
    if fixed:
        fixed_budget(code,join,q,s,f,g)
        return
    if padded:
        check_padded_budget(code,join,driver,q,s,f,g)
        return
    block(join,j+0x5b,f"""movzbl 0x28(%rsp),%ebx
xor %r14d,%r14d
test %bl,%bl
jne {j+0x6c:x}
mov 0x30(%rsp),%r14""")
    block(join,j+0x1d8,f"""movq $0x104,0x38(%rsp)
mov %rbp,%rdi
mov %r13,%rsi
mov %r14,%rdx
call {q:x}
lea 0x38(%rsp),%r13""")
    block(join,j+0x225,f"""call {e:x}
add $0x20,%rsp
mov %rbp,%rdi
mov %r12,%rsi
mov %rbx,%rdx
mov %r13,%rcx
call {f:x}""")
    block(join,j+0x1fe,"mov %r14,%rsi\nmov %rbx,%rdx\nmov %r13,%rcx")
    block(join,j+0x23f,"mov $0x828,%edx\nmov %rbx,%rdi\nxor %esi,%esi\ncall *%r15")
    block(join,j+0x256,"mov $0xc3c,%edx\nmov %r14,%rdi\nxor %esi,%esi\ncall *%r15")
    block(driver,e+0x44f,f"call {s:x}\ndec %r14\njne {e+0x440:x}")
    edges=transfers(driver,e,max(driver)+1)
    assert edges.count(f"call {s:x}")==1 and edges.count(f"call {g:x}")==1


def check_padded_budget(code,join,driver,q,s,f,g):
    j,e=min(join),min(driver)
    bpe=code("11bounded_bpe3bpe")
    b=min(bpe)
    block(join,j+0x5b,f"""movzbl 0x28(%rsp),%ebx
xor %r14d,%r14d
test %bl,%bl
mov %r15,0x10(%rsp)
jne {j+0x71:x}
mov 0x30(%rsp),%r14""")
    block(join,j+0x1d6,f"""movq $0x104,0x38(%rsp)
mov %rbp,%rdi
mov %r12,%rsi
mov %r14,%rdx
call {q:x}
lea 0x38(%rsp),%rbx""")
    block(join,j+0x1ff,"mov %r14,%rsi\nmov %r13,%rdx\nmov %rbx,%rcx")
    block(join,j+0x227,f"""call {e:x}
add $0x20,%rsp
mov %r15,%rdi
mov %r12,%rsi
mov %r13,%rdx
mov %rbx,%rcx
call {f:x}""")
    block(join,j+0x241,"mov $0x828,%edx\nmov %r13,%rdi\nxor %esi,%esi")
    block(join,j+0x25f,"mov $0xc3c,%edx\nmov %r14,%rdi\nxor %esi,%esi\ncall *%r15")
    block(driver,e+0x2e6,f"call {b:x}")
    block(bpe,b+0xcf,f"call {s:x}\nmov %rbx,%rsi\nmov %rax,%r13\ndec %r14\njne {b+0xc0:x}")
    edges=transfers(bpe,b,max(bpe)+1)
    assert edges.count(f"call {s:x}")==1 and edges.count(f"call {g:x}")==1


def accepted_pair(cover, genuine, verifier, *, pin=PAD_REJECTIONS_CLIENT, require_receiver=False):
    from check_trusted_mailbox_epoch import compare_real, prepared_fixture, prepared_shadow_controls
    prepared_shadow_controls()
    prepared_fixture(cover,verifier,shared=True,preloaded=True,shared_pin=pin)
    compare_real(cover,genuine,verifier,require_shadow=True,shared=True,preloaded=True,
                 require_confirmation=True,shared_pin=pin,require_receiver=require_receiver)
    shadow=json.loads((genuine/"shadow.json").read_bytes())
    assert shadow["prepared_public_request_sha256"]==digest(public_hello_request())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for field in ("client","helper","previous_helper"):
        parser.add_argument(field,type=Path)
    parser.add_argument("--record-bpe",action="store_true")
    parser.add_argument("--paired-bpe",action="store_true")
    parser.add_argument("--fixed-initialization",action="store_true")
    parser.add_argument("--pad-rejections",action="store_true")
    parser.add_argument("--accepted-pair", nargs=3, type=Path, metavar=("COVER","GENUINE","VERIFIER"))
    parser.add_argument("--malformed-pair", nargs=3, type=Path, metavar=("COVER","GENUINE","VERIFIER"))
    args=parser.parse_args()
    args.fixed_initialization = args.fixed_initialization or args.paired_bpe
    args.pad_rejections = args.pad_rejections or args.fixed_initialization
    if (args.accepted_pair or args.malformed_pair) and not args.pad_rejections:
        parser.error("paired capture replay requires --pad-rejections")
    record=args.record_bpe or args.pad_rejections
    if args.record_bpe:
        CLIENT="fca78e28eca89bd0616eb4534114e48cc4f3cb7b8653c7df7ed4b05d0ed94e6c"
        HELPER="d66d52f4fc2f9f8be93c2c300fda09edcc9be6e852829593dd4166839c1b8594"
    if args.pad_rejections:
        CLIENT=PAD_REJECTIONS_CLIENT
        HELPER=PAD_REJECTIONS_ENCODER
    if args.fixed_initialization:
        CLIENT, HELPER = FIXED_INIT_CLIENT, FIXED_INIT_ENCODER
    if args.paired_bpe:
        CLIENT, HELPER = PAIRED_BPE_CLIENT, PAIRED_BPE_ENCODER
    check(args.client,CLIENT,record=record,pad_rejections=args.pad_rejections,fixed=args.fixed_initialization,paired=args.paired_bpe)
    check(args.helper,HELPER,record=record,pad_rejections=args.pad_rejections,fixed=args.fixed_initialization,paired=args.paired_bpe)
    check_tokens(args.helper,args.previous_helper)
    compare_encoder(args.helper,args.previous_helper,padded=True,formatted=True)
    if args.pad_rejections:
        for executable in (args.helper,args.previous_helper):
            assert subprocess.check_output([executable],input=b"hello")==public_hello_request()
        for i in (0,32,63):
            bad=b"a"*i+b"\xff"+b"a"*(63-i)
            assert subprocess.check_output([args.helper],input=bad)==bytes(1052)
    if record:
        check_decomposition_capacity()
        # At 32 copies the prompt and its template fill all 165 ordering slots.
        witness = ("\u0390"*32).encode()
        expected, actual = (subprocess.check_output([exe], input=witness)
                            for exe in (args.previous_helper,args.helper))
        assert any(expected) and actual==expected
    if args.accepted_pair:
        accepted_pair(*args.accepted_pair,pin=CLIENT)
    if args.malformed_pair:
        from check_prompt_reader import reserved_pair
        reserved_pair(*args.malformed_pair,shared=True,require_confirmation=True,malformed=True,shared_pin=CLIENT)
    print("both BPE traversals, padded merge rounds and bounded request controls matched")
