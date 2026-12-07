"""Replay fixed-position packing on the three linked tokenizer entry points."""
import argparse
from pathlib import Path
import re

from canonical_candidate_profile import FIXED_POSITION_RECIPIENT, supervised_evidence
from check_bpe_tables_native import indirect_target
from check_bpe_workspace import instruction_count
from check_category_cache_native import check as check_categories
from check_fixed_added_native import check_added_kernels, check_build, check_fill
from check_emission_trace import check as check_emission_trace
from check_normalized_bytes_native import check_byte_placement
from check_record_normalization import check_normalization, emission_instructions
from check_pack_bounds import check as check_bounds
from check_pack_totals import checked_packing_kernels, ordinary_addresses
from check_piece_view_flow import check_piece_flow
from check_piece_scan_value import check as check_scan_value
from check_piece_length_value import check as check_length_value
from check_record_request_native import check_record_path, symbols
from check_wipe import block
from compare_response_decoder import Image


def caller_schedule(image, body, kernels):
    base = min(body)
    entry = base + 0x90
    end = base + 0x345
    block(body, base+0x74, "xor %r12d,%r12d")
    block(body, base+0x31c, f"""inc %r12
cmp $0x105,%r12
mov 0x18(%rsp),%rax
mov %r13,%rdx
jne {entry:x}""")
    ordinary = [op for pc, (_, op) in body.items() if pc <= end]
    writes = [op for op in ordinary if op.split()[0] not in ("cmp", "test", "push")]
    assert [op for op in writes if re.search(r"(?: |,)%r12(?:d|w|b)?$", op)] == [
        "xor %r12d,%r12d", "inc %r12", "pop %r12"]
    assert [op for op in writes if op.endswith(",%rsp")] == [
        "sub $0xc8,%rsp", "sub $0x8,%rsp", "add $0x20,%rsp", "add $0xc8,%rsp"]
    assert body[end][1] == "ret"
    calls, guards = [], {}
    external = []
    for pc, (_, op) in body.items():
        if pc > end:
            continue
        mnemonic, _, args = op.partition(" ")
        if mnemonic == "call":
            calls.append(kernels[int(args, 16)])
        if mnemonic.startswith("j"):
            target = int(args, 16)
            if pc == base+0x32e:
                guards[pc-base] = (260, 261)
            else:
                # check_bounds discharges these failure edges on the linked
                # instructions using the verified row and piece contracts.
                assert mnemonic in ("ja", "jb", "jae") and target > end
                while not body[target][1].startswith("call"):
                    assert body[target][1].split()[0] in ("lea", "mov", "xor")
                    target = body[target][0]
                assert image.names[indirect_target(image, body[target])].endswith("16slice_index_fail")
                guards[pc-base] = (0, 261)
        if mnemonic == "lea" or "nop" in op:
            continue
        for operand in re.split(r",(?![^()]*\))", args):
            if "(" in operand and not re.fullmatch(r"(?:0x[0-9a-f]+)?\(%rsp\)", operand):
                external.append((pc-base, operand))
    assert calls == ["read", "length", "store"] and len(guards) == 10
    assert external == [(0x40, "(%rdx)"), (0x48, "0x8(%rdx)"),
                        (0x4c, "0x28(%rdx)"), (0x50, "0x20(%rdx)")]
    return instruction_count(body, guards, dict.fromkeys(kernels, 0))


def check(binary, pin):
    image = Image(binary, pin)
    code = symbols(image)
    check_categories(binary, pin, fixed_record=True)
    check_normalization(image, code)
    # Bind the public offset scans that construct the packer's schedule.
    fill = code("15added_positions4fill")
    build = code("16segment_schedule5build")
    added = check_added_kernels(image, code)
    check_fill(fill, added)
    check_build(build)
    join = code("13byte_emission15encode_composed")
    caller = emission_instructions(join)
    assert check_emission_trace(image, code, join) == caller
    # Exercise address dependence and two different same-size pointer swaps.
    for offset, op in ((0xe0, "movl $0x0,0x18e0(%rsp,%rbx,1)"),
                       (0xc6, "mov %r13,0x60(%rsp)"), (0x6ca, "mov %rbp,%rdi")):
        pc = min(join)+offset
        changed = dict(join)
        changed[pc] = (join[pc][0],op)
        try:
            check_emission_trace(image,code,changed)
        except AssertionError:
            continue
        raise ValueError("accepted modified emission address or callee argument")
    bounded = code("22fixed_normalized_bytes7bounded")
    placement = code("22fixed_normalized_bytes5place")
    check_byte_placement(placement, bounded)
    from check_normalized_byte_values import check as check_byte_values
    check_byte_values(placement, bounded)
    block(join, min(join)+0x4d, f"call {min(bounded):x}")
    block(join, min(join)+0x145, f"call {min(fill):x}")
    block(join, min(join)+0x16b, f"call {min(build):x}")
    reduction, stores, serializer = check_record_path(image, code, ordered=True)
    local, total = check_packing(image, code, stores)
    return local, total, reduction, serializer, caller


def check_packing(image, code, stores):
    kernels, cost = checked_packing_kernels(image, code("16record_segmenter5store"), stores // 261)
    gather_name, = (n for n in image.functions if re.search("11fixed_pieceNt.*4Full2at$", n))
    gather = code(gather_name)
    scan = code("11fixed_piece4scan")
    length = code("11fixed_piece14charged_length")
    check_scan_value(image, scan)
    check_piece_flow(image,length,gather,scan)
    check_length_value(length,gather,scan)
    pack = code("12ordered_pack4pack")
    local = caller_schedule(image, pack, kernels)
    check_bounds(pack, kernels)
    base = min(pack)
    block(pack, base+0xb2, f"mov %r12,%rsi\ncall {next(k for k,v in kernels.items() if v == 'read'):x}")
    block(pack, base+0x2e6, "mov %r12,%rdx")
    failures = {pc for pc, (_, op) in pack.items() if op.startswith("call *")}
    ordinary_addresses(pack, failures, kernels, fixed_record=True)
    # The shifted category pointer can depend on private segment boundaries.
    # Swapping it into the full-allocation field must fail at the length call.
    changed = pack.copy()
    pc = min(pack) + 0x1ff
    block(pack, pc, "mov %rdi,0x48(%rsp)")
    changed[pc] = pack[pc][0], "mov %rdx,0x48(%rsp)"
    try:
        ordinary_addresses(changed, failures, kernels, fixed_record=True)
    except AssertionError:
        pass
    else:
        raise ValueError("accepted shifted category base for piece scan")
    # Reject an indexed descriptor read and a back edge driven by a different register.
    for offset, replacement in ((0x31f, "cmp $0x105,%r13"), (0x40, "mov (%rdx,%r12,1),%rax")):
        changed = pack.copy()
        pc = min(pack) + offset
        changed[pc] = (pack[pc][0], replacement)
        try:
            caller_schedule(image, changed, kernels)
        except (AssertionError, ValueError):
            continue
        raise ValueError("accepted modified packing schedule")
    return local, local+261*cost


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    args = parser.parse_args()
    evidence = supervised_evidence(FIXED_POSITION_RECIPIENT)
    for key, name in (("client", "nitro-client"), ("encoder", "mailbox-encode"),
                      ("reference", "v3-verified-recipient")):
        path = args.release / name
        pin = evidence[key]["sha256"]
        local, pack, reduction, serializer, caller = check(path, pin)
        assert (local, pack, reduction, serializer, caller) == (39711, 28679502, 12306838201, 1381, 3538)
        print(f"{name} {pin}: {local} caller, {pack} packing, {reduction} reduction, {serializer} serialization, {caller} emission caller")
