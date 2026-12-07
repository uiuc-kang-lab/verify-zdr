"""Transfer unchanged decoder kernels to v4 and check its linked cache record reader."""
import argparse
import json
from pathlib import Path

from check_admitted_ordering import UNPACK_SERVICE
from check_borrowed_records import SERVICE as BORROWED_SERVICE
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_wipe import block
from compare_response_decoder import Image


def check_record_body(body):
    b = min(body)
    # The five conditional branches use only the requested index and the
    # descriptor. No word of the cache backing array is read here.
    block(body,b,f"""mov %rdx,%rax
mov (%rsi),%rcx
mul %rcx
jo {b+0x1f:x}
cmpb $0x0,0x20(%rsi)
je {b+0x2e:x}
mov %rax,%r8
add %rcx,%r8
jb {b+0x1f:x}
cmp 0x18(%rsi),%r8
jbe {b+0x3d:x}""")
    for offset,error in ((0x1f,2),(0x2e,0)):
        block(body,b+offset,f"""movb ${error:#x},0x8(%rdi)
movq $0x0,(%rdi)
mov %rdi,%rax
ret""")
    block(body,b+0x3d,f"""mov 0x10(%rsi),%rdx
cmp %rdx,%r8
ja {b+0x5d:x}
lea 0x0(,%rax,4),%rax
add 0x8(%rsi),%rax
mov %rax,(%rdi)
mov %rcx,0x8(%rdi)
mov %rdi,%rax
ret""")
    # 262 positions x 28 layers, width 2,048 u32 words. A live valid
    # descriptor has nonempty aligned Rust backing storage. For a record in
    # the initialized prefix, both end bounds pass and no product overflows.
    last = (262*28-1)*2048
    assert last+2048 < 1<<64 and 4*(last+2048) < 1<<63
    return sum(pc < b+0x1f or b+0x3d <= pc < b+0x5d for pc in body)


def check_cache(image):
    record = instructions(image.path,"5cacheNtB2_7KvCache6record","T")
    count = check_record_body(record)
    last = max(record)
    assert image.names[indirect_target(image,record[last])].endswith("16slice_index_fail")
    assert count == 20
    attention = instructions(image.path,"17decoder_attention3run","T")
    b = min(attention)
    call = block(attention,b+0x8ac,"add $0x20,%rsi\nlea 0x58(%rsp),%rdi\nmov %r13,%rdx")
    assert indirect_target(image,attention[call]) == min(record)
    # This site is in an alternative path. Do not charge one such call per
    # score: the compiler also emits inlined cache indexing on the main path.
    block(attention,attention[call][0],f"cmpq $0x0,0x58(%rsp)\njne {b+0x9da:x}")
    changed = record.copy()
    pc = min(record)+0x46
    changed[pc] = record[pc][0],"lea 0x0(,%rax,8),%rax"
    try:
        check_record_body(changed)
    except ValueError as err:
        if "lea" not in str(err):
            raise
    else:
        raise ValueError("accepted an eight-byte stride in the u32 cache")
    return count


def compare_helpers(before, after):
    helpers = ("9embedding4scan","7decoder6matvec","11transformer4norm",
               "4sqrt5sqrtf","15v3_binary32_div11v3_div_bits")
    counts = {}
    for suffix in helpers:
        left, = (name for name in before.functions if name.endswith(suffix))
        right, = (name for name in after.functions if name.endswith(suffix))
        old, new = before.instructions(left), after.instructions(right)
        if old != new:
            raise ValueError(f"different linked instructions in {suffix}")
        counts[suffix] = len(new)
    for symbol, length in (("memcpy",50),("memset",196)):
        if before.primitive(symbol,length) != after.primitive(symbol,length):
            raise ValueError(f"different linked {symbol}")
    pairs = {(addr, after.references[name,site]) for (name,site),addr in before.references.items()}
    if len({a for a,_ in pairs}) != len(pairs) or len({b for _,b in pairs}) != len(pairs):
        raise ValueError("inconsistent reference relocation across helpers")
    return counts


def check_current(image,z3=None):
    from check_enrolled_attention_progress import check as attention_progress, complete_step
    from check_enrolled_kernels import check as kernels
    from check_enrolled_layers import check as layers
    from check_enrolled_append import check as append
    from check_enrolled_attention import check as attention
    from check_exp import check as exp
    from check_sqrt import check as sqrt
    from check_binary32_div import schedule
    result = dict(cache_append=append(image),
                bf16_kernels=kernels(image,z3),
                attention_progress=attention_progress(image,z3),
                bf16_step=layers(image),
                initialized_cache_record_instructions=check_cache(image),
                attention_caller_audited_sites=attention(image),
                exp_instructions=exp(image.path,"7v3_math3exp","t")["instructions"],
                sqrt_instructions=sqrt(image.path)["retired_instructions"],
                division_instructions=schedule(image.path))
    calls = result["bf16_step"]["calls"]
    div = result["division_instructions"]
    subtotal = (result["bf16_step"]["caller_instructions"] + sum(result["bf16_kernels"].values())
                + calls["7v3_math3exp"]*result["exp_instructions"]
                + calls["15v3_binary32_div11v3_div_bits"]*div
                + calls["11transformer4norm"]*(2*div+result["sqrt_instructions"]))
    import re
    proof=Path(__file__).with_name("generate_instruction_count.rs").read_text()
    declared,=re.findall(r"^pub const STEP_COMPUTE:u64=(\d+);$",proof,re.M)
    assert subtotal == int(declared)
    result["step_excluding_attention_and_libc_bodies"] = subtotal
    from check_decoder_placement import check as placement
    assert placement(image)==8
    result["complete_step"] = complete_step(image,result)
    return result


def check(current, borrowed=None):
    image = Image(current,UNPACK_SERVICE)
    result = check_current(image)
    if borrowed is not None:
        result["unchanged_helper_sites"] = compare_helpers(Image(borrowed,BORROWED_SERVICE), image)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--borrowed-service",type=Path)
    parser.add_argument("service",type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.service,args.borrowed_service),indent=2))
