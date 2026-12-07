"""Check the integrated 261-word reduction in the enrolled ELF images."""
import argparse
from pathlib import Path
import re

from check_bpe_tables_native import MERGE_DIGEST, accepted_pair, check_tables, indirect_target
from check_bpe_workspace import instruction_count
from check_cache import instructions
from check_canonical_input import check as check_canonical_input
from check_pack_totals import check as check_pack_totals, check_controls as check_pack_controls
from check_shared_client import check_role_selection
from check_progress_checkpoint import check as check_checkpoint
from progress_forecast import RECORD_INSTRUCTIONS
from check_record_address_flow import check_flow
from check_composition_native import transfers
from check_prompt_reader import reserved_pair
from check_wipe import block
from compare_response_decoder import Image, digest
from trusted_mailbox_epoch import RECORD_MERGES_CLIENT, RECORD_MERGES_ENCODER, ORDERED_PACK_CLIENT, ORDERED_PACK_ENCODER, CANONICAL_CLIENT, CANONICAL_ENCODER, CONTIGUOUS_RECEIPT_CLIENT, CONTIGUOUS_RECEIPT_ENCODER, ATOMIC_RELEASE_CLIENT, PUBLIC_NOTIFICATION_CLIENT, ISOLATED_LATCH_CLIENT, STACK_LATCH_CLIENT, PLACED_NOTIFICATION_CLIENT


def check(path, pin):
    image = Image(path, pin)
    canonical_clients = (CANONICAL_CLIENT, CONTIGUOUS_RECEIPT_CLIENT, ATOMIC_RELEASE_CLIENT, PUBLIC_NOTIFICATION_CLIENT, ISOLATED_LATCH_CLIENT, STACK_LATCH_CLIENT, PLACED_NOTIFICATION_CLIENT)
    canonical = pin in (*canonical_clients, CANONICAL_ENCODER, CONTIGUOUS_RECEIPT_ENCODER)
    ordered = canonical or pin in (ORDERED_PACK_CLIENT, ORDERED_PACK_ENCODER)
    if pin in (ORDERED_PACK_CLIENT,*canonical_clients):
        check_checkpoint(image, contiguous_receipt=pin == CONTIGUOUS_RECEIPT_CLIENT,
                         stack_latch=pin == STACK_LATCH_CLIENT)

    if pin == STACK_LATCH_CLIENT:
        from check_stack_notification import role_selection
        role_selection(image)
    elif pin in canonical_clients:
        check_role_selection(image, canonical=True)

    code = symbols(image)
    if canonical:
        assert check_canonical_input(image,code) == (4185,1637,5848)
    reduction, stores, serialized = check_record_path(image, code, ordered=ordered)
    pack_counts = None
    if ordered:
        pack_counts = check_pack_totals(image, code("12ordered_pack4pack"),
                                        code("16record_segmenter5store"), stores // 261)
    return reduction, stores, serialized, pack_counts


def symbols(image):
    def code(suffix):
        name, = (n for n in image.functions if n.endswith(suffix))
        return instructions(image.path, name, image.functions[name])
    return code


def check_record_path(image, code, *, ordered):
    emit = code("13byte_emission15encode_composed")
    e = min(emit)
    r = min(code("16record_segmenter6PinnedEBa_"))
    w = min(code("19record_piece_merges9write_ids"))
    if ordered:
        pack = code("12ordered_pack4pack")
        block(emit,e+0x1e1,f"""mov %rbp,%rax
xor $0x105,%rax
mov 0x39e8(%rsp),%rcx
xor $0x105,%rcx
or %rax,%rcx
jne {e+0xbe0:x}""")
        assert transfers(emit,e+0x6ad,e+0x6d5) == [
            f"call {min(pack):x}", f"call {r:x}", f"call {w:x}"]
    else:
        encode = code("16record_segmenter6encode")
        block(emit, e+0x1f1, f"""mov %r15,%rax
xor $0x105,%rax
mov 0x35f8(%rsp),%rcx
xor $0x105,%rcx
or %rax,%rcx
jne {e+0x29b:x}""")
        assert transfers(emit, e+0x212, e+0x233) == [f"call {min(encode):x}"]
        assert transfers(encode, min(encode)+0x8ce, min(encode)+0x8e3) == [
            f"call {r:x}", f"call {w:x}"]

    return check_reduction(image, code)


def check_reduction(image, code):
    byte, pair = check_tables(image, code, paired=False)
    reduce = code("16record_segmenter6PinnedEBa_")
    store = code("16record_segmenter5store")
    write = code("19record_piece_merges9write_ids")
    get = code("19record_piece_merges9PairTable3get")
    choose, compact, gather = (code("19record_piece_merges" + suffix) for suffix in
                               ("10choose_row", "7compact", "6gather"))
    r, s, w = map(min, (reduce, store, write))
    # The three indirect calls share the same fixed full-table wrapper.
    end, asm = get[min(get)]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rdi", asm)
    assert digest(image.data(".rodata", end+int(disp[1],16), 2422192)) == MERGE_DIGEST
    block(get, end, f"mov $0x24f5b,%r8d\nxor %ecx,%ecx\njmp {min(pair):x}")
    sites = [r+n for n in (0x44, 0xfd, 0x116)]
    assert all(indirect_target(image, reduce[pc]) == min(get) for pc in sites)
    calls = [reduce[pc][1] for pc in sites]
    assert transfers(reduce, r, max(reduce)+1) == [
        calls[0], f"jne {r+0x30:x}", f"call {min(choose):x}", f"call {min(compact):x}",
        *[f"call {min(gather):x}"]*3, *calls[1:],
        f"jne {r+0x150:x}", f"jne {r+0x90:x}", "ret"]
    block(reduce,r+0x23,"mov $0x1,%r12d")
    block(reduce,r+0x79,f"cmp $0x106,%r12\njne {r+0x30:x}")
    block(reduce,r+0x82,"lea 0x10(%rsp),%r12")
    block(reduce,r+0x90,f"mov %rax,0x30(%rsp)\nmov %r12,%rdi\nmov %rbx,%rsi\ncall {min(choose):x}")
    assert [asm for _,asm in choose.values() if asm.endswith(("(%rdi)",))] == [
        "mov %ecx,(%rdi)", "mov %eax,0x4(%rdi)", "mov %r8d,0x8(%rdi)"]
    block(reduce,r+0x24b,f"cmp $0x105,%rcx\njne {r+0x150:x}")
    block(reduce,r+0x25d,f"inc %rax\ncmp $0x104,%rax\njne {r+0x90:x}")
    for body, back, compare, reg, count in ((choose,0x30,0x84,"r11",261),
            (compact,0x30,0x98,"r10",261),(gather,0x10,0x36,"rdx",262)):
        start = min(body)
        assert transfers(body,start,max(body)+1) == [f"jne {start+back:x}", "ret"]
        block(body,start+compare,f"cmp ${count:#x},%{reg}\njne {start+back:x}")

    # Raw slice has length 261 by the verified entry contract. The bounds
    # failure at index == slice.len() is unreachable before the loop exits.
    assert transfers(store,s,s+0xf8) == [f"je {s+0xf8:x}", f"jne {s+0x30:x}",
        f"call {min(byte):x}", f"jne {s+0xa0:x}", "ret"]
    block(store,s+0x30,f"cmp %r8,%rsi\nje {s+0xf8:x}")
    block(store,s+0x59,f"inc %r8\ncmp $0x105,%r8\njne {s+0x30:x}")
    block(store,s+0xdb,f"inc %rax\ncmp $0x105,%rax\njne {s+0xa0:x}")
    assert transfers(write,w,max(write)+1) == [f"jne {w+0x30:x}", "ret"]
    block(write,w+0x82,f"movdqu %xmm5,-0x8(%rsi,%rax,4)\nadd $0x4,%rax\ncmp $0x106,%rax\njne {w+0x30:x}")
    block(write,w+0xba,"mov %ecx,0x410(%rsi)\nret")
    check_flow(image, byte, pair, get, choose, compact, gather, reduce, store, write)

    # Count the ordinary path directly in the checked instruction listings.
    # The binary search visits both children, including empty intervals.
    count = instruction_count
    empty = count(pair,{0x14:(0,1)}, {})
    inner = count(pair,{0x14:(1,1),0x3a:(0,1)}, {min(pair):0})
    lookup = len(get) + 151387*inner + 151388*empty
    choose_cost = count(choose,{0x8b:(260,261)}, {})
    compact_cost = count(compact,{0x9f:(260,261)}, {})
    gather_cost = count(gather,{0x3d:(261,262)}, {})
    def sites_between(lo, hi):
        return sum(lo <= pc-r < hi for pc in reduce)
    local = (sites_between(0,0x30) + 261*sites_between(0x30,0x82)
             + sites_between(0x82,0x90) + 260*(sites_between(0x90,0x150)
             + 261*sites_between(0x150,0x258) + sites_between(0x258,0x26c))
             + sites_between(0x26c,0x27b))
    reduction = local + 781*lookup + 260*(choose_cost+compact_cost+3*gather_cost)
    table_cost = count(byte,{0x4b:(255,256)}, {})
    store_cost = count(store,{0x33:(0,261),0x63:(260,261),0xe4:(260,261)}, {min(byte):table_cost})
    serialized = count(write,{0x92:(64,65)}, {})
    return reduction, 261*store_cost, serialized


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("encoder", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--atomic-release", action="store_true")
    group.add_argument("--contiguous-receipt", action="store_true")
    group.add_argument("--canonical-input", action="store_true")
    group.add_argument("--ordered-packing", action="store_true")
    parser.add_argument("--replay", type=Path, metavar="OFFER_VERIFIER")
    args = parser.parse_args()
    client, encoder, profile = ((ORDERED_PACK_CLIENT, ORDERED_PACK_ENCODER, "ordered-pack")
                                if args.ordered_packing else (RECORD_MERGES_CLIENT, RECORD_MERGES_ENCODER, "record-merges"))
    if args.canonical_input:
        client, encoder, profile = CANONICAL_CLIENT, CANONICAL_ENCODER, "canonical-input"
    if args.contiguous_receipt:
        client, encoder, profile = CONTIGUOUS_RECEIPT_CLIENT, CONTIGUOUS_RECEIPT_ENCODER, "contiguous-receipt"
    if args.atomic_release:
        client, encoder, profile = ATOMIC_RELEASE_CLIENT, CANONICAL_ENCODER, "atomic-release"
    counts = check(args.client, client)
    assert counts == check(args.encoder, encoder)
    assert counts[0] == RECORD_INSTRUCTIONS
    if args.canonical_input or args.contiguous_receipt or args.atomic_release:
        print("bounded validation 4185, canonical input mask 1637, complete bounded entry prefix 5848 instructions")
    print(f"record reduction {counts[0]}, packing stores {counts[1]}, serializer {counts[2]}")
    if counts[3]:
        check_pack_controls()
        (low, mask), path_count = counts[3]
        high, size = low + mask.bit_length() - 1, bin(mask).count("1")
        assert (low, high, size) == (28_646_082, 28_673_778, 27_326)
        print(f"ordinary packing caller path upper bound {path_count} ({path_count.bit_length()} bits)")
        print(f"ordinary packing {low}..{high}, {size} possible totals in the CFG bound")
    if args.replay:
        base = Path(__file__).resolve().parent
        accepted_pair(base/f"{profile}-accepted-cover-fixture", base/f"{profile}-accepted-genuine-fixture",
                      args.replay, pin=client)
        reserved_pair(base/f"{profile}-malformed-cover-fixture", base/f"{profile}-malformed-genuine-fixture",
                      args.replay, shared=True, require_confirmation=True, malformed=True,
                      shared_pin=client)
