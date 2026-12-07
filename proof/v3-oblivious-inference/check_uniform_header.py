"""Check the compiled response header for the fixed-work qualification client."""
from check_record_address_flow import audit
from check_cache import instructions
from check_bpe_tables_native import indirect_target
from check_wipe import block


def check_header(image, *, fixed_unpack=False):
    code = instructions(image.path,"7records17validate_response","T")
    b = min(code)
    # Underflow denotes a short header. The second comparison rejects an
    # oversized body, using the logical record length and configured limit.
    block(code,b,f"""mov %rdx,%r8
mov %rsi,%rax
sub $0xa,%rax
setb %dl
cmp %rcx,%rax
seta %al
or %dl,%al
je {b+0x1a:x}
xor %eax,%eax
ret""")
    # The two 64-bit loads cover every identifier byte. The status and
    # return discriminant occupy DL and AL in the Rust Option<u8> ABI.
    end = block(code,b+0x1a,"""mov 0x1(%rdi),%rcx
movzbl 0x9(%rdi),%edx
cmpb $0x2,(%rdi)
sete %dil
cmp $0x4,%dl
setb %r9b
test %dl,%dl
sete %r10b
cmp $0xa,%rsi
sete %al
or %r10b,%al
cmp (%r8),%rcx
sete %cl
and %dil,%cl
and %r9b,%al
and %cl,%al
ret""")
    assert end == code[max(code)][0]
    audit(image,code,{"rdi","rsi","rdx","rcx"},{})

    # Resolve the predicate at both framed-record call sites. The
    # caller can act on validity only after the complete header check.
    sites = [("10operations7accepts",0x1a)]
    if not fixed_unpack:
        sites.append(("10operations6unpack",0x7c))
    for name, offset in sites:
        caller = instructions(image.path,name,"T")
        assert indirect_target(image,caller[min(caller)+offset]) == b
