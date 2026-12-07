"""Check role dispatch after authentication in the uniform-qualification client."""
from check_bpe_tables_native import indirect_target
from check_timed_poll import dominates
from check_wipe import block


def role_entries(image, routine, string_at, main, entry, arm, gate, *, uniform_exchange=False):
    # Linker/code-generation offsets in the two separately pinned main functions.
    # The authenticated dispatch edges and ASCII comparisons are shared.
    exchange_offsets = {
        0x764:0x76d, 0x77e:0x787, 0x79a:0x7a6, 0x7e3:0x7ef,
        0x7eb:0x7f7, 0x7f8:0x804, 0x809:0x815, 0x846:0x852,
        0x874:0x883, 0x87a:0x889, 0x882:0x891, 0x889:0x898,
        0x896:0x8a5, 0x89c:0x8ab, 0x8a7:0x8b6, 0x8ad:0x8bc,
        0x8c1:0x8d0, 0x8c3:0x8d2, 0x8c7:0x8d6, 0x8c9:0x8d8,
        0x8da:0x8e9, 0x8dc:0x8eb, 0x915:0x924, 0x91f:0x933,
        0x92f:0x943, 0x935:0x949, 0x9d4:0x9eb, 0xa0d:0xa24,
    }
    def pc(offset):
        return main + (exchange_offsets[offset] if uniform_exchange else offset)
    def check(offset, lines):
        block(entry, pc(offset), lines)
    auth = int(entry[pc(0x764)][1].split()[1],16)
    assert "13connect_nitro" in image.names[auth]
    check(0x764, f"""call {auth:x}
movzbl 0x233(%rsp),%r12d
mov 0x110(%rsp),%r13
cmp $0x2,%r12b
jne {pc(0x79a):x}""")
    check(0x7e3, f"""lea 0x110(%rsp),%rdi
call {arm:x}
cmpl $0x1,0x110(%rsp)
jne {pc(0x809):x}""")
    check(0x809, f"""mov 0x118(%rsp),%r12
mov 0x120(%rsp),%rax
mov %r12,0xe0(%rsp)
mov %rax,0x70(%rsp)
mov %rax,0xe8(%rsp)
lea 0xe0(%rsp),%rdi
call {gate:x}
mov %rax,%r13
test %rax,%rax
mov 0x48(%rsp),%{"r14" if uniform_exchange else "rbx"}
je {pc(0x87a):x}""")
    string_at(entry, pc(0x882), b"V3_TRUSTED_CLIENT_ROLE")
    check(0x889, """lea 0xf0(%rsp),%rdi
mov $0x16,%edx""")
    check(0x89c, f"""mov 0xf0(%rsp),%r15
test %r15,%r15
jne {pc(0x935):x}
mov 0x100(%rsp),%rax
mov 0x108(%rsp),%rcx
cmp $0x5,%rcx
je {pc(0x91f):x}
cmp $0x7,%rcx
jne {pc(0x935):x}
mov $0x756e6567,%ecx
xor (%rax),%ecx
mov $0x656e6975,%edx
xor 0x3(%rax),%edx
or %ecx,%edx
jne {pc(0x935):x}""")
    check(0x91f, f"""mov $0x65766f63,%ecx
xor (%rax),%ecx
movzbl 0x4(%rax),%eax
xor $0x72,%eax
or %ecx,%eax
je {pc(0x9d4):x}""")
    terminal = pc(0x874)
    assert image.names[indirect_target(image,entry[terminal])].endswith("18handle_alloc_error")
    dominates(entry, pc(0x7eb), (pc(0x77e), pc(0x79a)), (terminal,))
    for site in (0x87a, 0x896):
        for src, dst in ((0x7f8,0x809),(0x846,0x87a)):
            dominates(entry, pc(site), (pc(src),pc(dst)), (terminal,))
    roles = (
        ("15genuine_request", 0x915, ((0x8c1,0x8c3),(0x8c7,0x8c9),(0x8da,0x8dc))),
        ("13cover_request", 0xa0d, ((0x8c1,0x91f),(0x92f,0x9d4))),
    )
    for suffix, call, edges in roles:
        target, _ = routine("12nitro_client" + suffix)
        check(call, f"call {target:x}")
        for src, dst in ((0x77e,0x79a),(0x7f8,0x809),(0x846,0x87a),(0x8a7,0x8ad),*edges):
            dominates(entry, pc(call), (pc(src),pc(dst)), (terminal,))
