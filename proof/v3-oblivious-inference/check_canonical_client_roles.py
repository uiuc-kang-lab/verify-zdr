"""Check the normal x86 candidate's authenticated role selector and preparation calls."""
import argparse
import re
import tempfile
from pathlib import Path

from check_cache import instructions
from check_shared_client import check_role_selection
from check_timed_poll import dominates
from compare_response_decoder import Image, digest

CLIENT = '31a5268a3e8f70478bda450e553669bb3777731db527acc142ba6e50641e47c8'


SUPERVISED_CLIENT = '18e024e77a37cf0a2ea667ef6155359ec11922c65030f311be05e0bab7ad3f59'


def fixed_round_roles(image, *, uniform_publication=False, uniform_decode=False, framed=False):
    from check_early_cutoff import check_entry
    from check_wipe import block
    routine, _, _, _ = check_entry(image, uniform_publication=uniform_publication, uniform_decode=uniform_decode, framed=framed)
    role_register = "rbx" if uniform_publication else "r14"
    cover_entry, cover_call = (0x6ab, 0x6e4) if uniform_publication else (0x6cc, 0x705)
    invalid, cover_literal, cover_branch = 0x60d, 0x5f7, 0x607
    if uniform_decode and not framed:
        invalid, cover_literal, cover_branch = 0x612, 0x5fc, 0x60c
        cover_entry, cover_call = 0x6d1, 0x70a
    base, code = routine("12nitro_client4main")
    block(code, base+0x577, f"""mov 0x70(%rsp),%{role_register}
test %{role_register},%{role_register}
jne {base+invalid:x}
mov 0x80(%rsp),%rax
mov 0x88(%rsp),%rcx
cmp $0x5,%rcx
je {base+cover_literal:x}
cmp $0x7,%rcx
jne {base+invalid:x}
mov $0x756e6567,%ecx
xor (%rax),%ecx
mov $0x656e6975,%edx
xor 0x3(%rax),%edx
or %ecx,%edx
jne {base+invalid:x}""")
    block(code, base+cover_literal, f"""mov $0x65766f63,%ecx
xor (%rax),%ecx
movzbl 0x4(%rax),%eax
xor $0x72,%eax
or %ecx,%eax
je {base+cover_entry:x}""")
    if uniform_decode:
        # check_entry identifies the seconds saved in r12 and the nanoseconds
        # at rsp+0x20 after arming. Both request ABIs take these as args 4/5.
        for role, load, call in (("15genuine_request",0x5e5,0x5ed),("13cover_request",cover_call-8,cover_call)):
            target, _ = routine("12nitro_client"+role)
            block(code,base+load,f"mov %r12,%rcx\nmov 0x20(%rsp),%r8\ncall {target:x}")
            dominates(code,base+call,(base+load,code[base+load][0]),(base+0x552,))
            dominates(code,base+call,(base+load+3,base+call),(base+0x552,))
    for call, guards in ((0x5ed, ((0x599,0x59b),(0x59f,0x5a1),(0x5b2,0x5b4))),
                         (cover_call, ((0x599,cover_literal),(cover_branch,cover_entry)))):
        for src,dst in ((0x57f,0x585), *guards):
            dominates(code,base+call,(base+src,base+dst),(base+0x552,))


def check(image, supervised=False, fixed_round=False, *, uniform_publication=False, uniform_qualification=False, uniform_unpack=False, uniform_exchange=False, uniform_decode=False, allocation_free_withheld=False, common_refusal=False):
    # Reuse the historical canonical selector proof, including authentication,
    # release arming, env::var and every success edge required to reach each call.
    if (allocation_free_withheld or common_refusal) and not uniform_decode:
        raise ValueError("allocation-free withholding requires the post-cutoff decoder")
    if uniform_exchange or uniform_decode:
        from check_early_cutoff import check_entry
        from check_record_request_native import symbols
        from check_uniform_exchange_entry import check_entries
        from check_uniform_exchange_publication import check_checkpoint_publication
        from check_uniform_header import check_header
        from check_uniform_unpack import check_unpack
        if uniform_decode:
            from check_uniform_decode import check_checkpoint_publication
            fixed_round_roles(image, uniform_decode=True)
        else:
            check_entry(image, uniform_exchange=True)
        check_header(image, fixed_unpack=True)
        check_unpack(image)
        check_entries(image, symbols(image), uniform_decode=uniform_decode)
        if uniform_decode:
            check_checkpoint_publication(image,allocation_free_withheld=allocation_free_withheld,common_refusal=common_refusal)
        else:
            check_checkpoint_publication(image)
        return
    if uniform_qualification or uniform_unpack:
        from check_early_cutoff import check_entry
        from check_record_request_native import symbols
        from check_refused_records import check as check_record_callers
        from check_uniform_header import check_header
        from check_uniform_qualification import check_checkpoint_publication
        check_entry(image, uniform_qualification=True)
        check_header(image, fixed_unpack=uniform_unpack)
        if uniform_unpack:
            from check_uniform_unpack import check_unpack
            check_unpack(image)
        check_record_callers(image, symbols(image), publication_check=check_checkpoint_publication)
        return
    if uniform_publication:
        from check_record_request_native import symbols
        from check_refused_records import check as check_record_callers
        fixed_round_roles(image, uniform_publication=True)
        check_record_callers(image, symbols(image))
        return
    if fixed_round:
        fixed_round_roles(image)
    else:
        check_role_selection(image, canonical=True, std_crate='Cs7vk6Ryjvx3o_3std')
    sites = ([('15genuine_request',0x230,0x4ca),('13cover_request',0x2d2,0x5b1)] if supervised else
             [('15genuine_request',0x230,0x3ca),('13cover_request',0x2da,0x4ca)])
    if fixed_round:
        sites = [('15genuine_request',0x101,0x319),('13cover_request',0x219,0x407)]
    for role, prep, encode in sites:
        code = instructions(image.path, '12nitro_client'+role, 't')
        entry = min(code)
        for offset, name in [(prep,'9v3_prompt19prepare_padded_read'),(encode,'7v3_wire14encode_request')]:
            end, asm = code[entry+offset]
            operand = re.fullmatch(r'call \*(-?0x[0-9a-f]+)\(%rip\)', asm)
            if not operand:
                raise ValueError(f'expected indirect {name} call in {role}')
            target = image.slots.get(end + int(operand[1],16))
            if not image.names.get(target,'').endswith(name):
                raise ValueError(f'different {name} target in {role}')
        dominates(code, entry+encode, (entry+prep,code[entry+prep][0]))


def negative_controls(image, supervised=False):
    # Test the code-level checks separately from the caller's whole-ELF pin.
    base, _, file_offset = image.sections['.text']
    main = instructions(image.path,'12nitro_client4main','t')
    entry = min(main)
    genuine, cover = (int(main[entry+s][1].split()[1],16) for s in (0x4e3,0x5f4))
    def call_at_genuine_site(target):
        return b'\xe8' + (target - (entry+0x4e3+5)).to_bytes(4,'little',signed=True)
    with tempfile.TemporaryDirectory() as tmp:
        for name, offset, old, new, expected in [
            ('changed-genuine-bytes', 0x4a5, b'\xb9genu', b'\xb9aenu', 'different instruction:'),
            ('swapped-role',0x4e3,call_at_genuine_site(genuine),call_at_genuine_site(cover),
             'unexpected shared call at entry offset'),
        ]:
            raw = bytearray(image.raw)
            at = entry + offset - base + file_offset
            if raw[at:at+len(old)] != old:
                raise ValueError('unexpected mutation anchor')
            raw[at:at+len(old)] = new
            mutant = Path(tmp)/name
            mutant.write_bytes(raw)
            try:
                check(Image(mutant,digest(raw)),supervised=supervised)
            except ValueError as error:
                if not str(error).startswith(expected):
                    raise
                continue
            raise ValueError(f'accepted changed selector {name}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('client',type=Path)
    cli.add_argument("--supervised",action="store_true",help="verify the independent service client pin and call sites")
    args = cli.parse_args()
    image = Image(args.client, SUPERVISED_CLIENT if args.supervised else CLIENT)
    check(image,supervised=args.supervised)
    negative_controls(image,supervised=args.supervised)
    print('Both post-authentication roles reach canonical preparation and encoding; two selector controls rejected.')
