"""Check the linked tokenizer stages and record preparation in all three admitted-ordering binaries."""
import argparse
import json
from pathlib import Path

from addressed_reference import digest_size
from canonical_candidate_profile import FIXED_POSITION_RECIPIENT, MEASURED_IMAGES
from check_pack_bounds import check_schedule_rows
from check_preloaded_recipient import check_envelopes
from check_fixed_order_native import check_insert
from check_ordering_trace import check as check_trace
from check_emission_trace import check as check_emission
from check_bpe_workspace import instruction_count
from check_category_cache_native import category_instructions, check_category_kernels
from check_composition_native import check_composition_flow, check_rounds
from check_decomposition_native import check_borrowed_scan, check_pack
from check_fixed_added_native import check_added_kernels, check_build, check_fill
from check_fixed_record_pack import check_packing
from check_normalized_bytes_native import check_placement
from check_refused_records import check as check_records, check_mailbox
from check_record_address_flow import audit
from check_piece_row_value import check as check_piece_row_value
from check_category_values import check as check_category_values
from check_combining_values import check as check_combining_values
from check_record_normalization import caller_instructions, check_classes, check_formatter, frame_layout, specialized
from check_record_utf8 import check as check_utf8_step, check_suffix
from check_record_request_native import check_reduction, symbols
from check_tokenizer_libc import check as check_libc
from check_tokenizer_memory_calls import check_added, check_preparation_input, preserved, resolver_slots, slot
from check_wipe import block
from check_wire_serializer import check_slots
from check_choose_values import check as check_choose_values
from check_compact_values import check as check_compact_values
from check_pack_store_values import check as check_store_values
from check_reducer_rows import check as check_reducer_rows
from check_table_values import check as check_table_values
from compare_response_decoder import Image


# Static executable measurements from the clean candidate build.
CANDIDATE = {
    "nitro-client": "269e46c8b1952984b3096e64d8af38e9dedf210d65ea4ca57cf6ab16722ff492",
    "mailbox-encode": "c99e0c92ca4cf12c6deda99a40710f0b07b04fb204b6e95d5ed185ff236266a8",
    "v3-verified-recipient": "1349ad797f1627234256feb256488c98aac1daccaa8fcfb1d59dc2db7e649761",
}


QUALIFICATION_CANDIDATE = {
    **CANDIDATE,
    "nitro-client": "da8ca7b2b305951a394f1d90136974cc47317a647a354b286b6f7529ce805e70",
}


UNPACK_CANDIDATE = {
    **QUALIFICATION_CANDIDATE,
    "nitro-client": "16e5b8ea378a524d081682f51fff79b42bbcf7450cf288f638894f693cd77471",
}
UNPACK_SERVICE = "926eb519e4918aab47768c5ee2e7410d6b558520e39e2ef763cbc3a8a15c8e03"
NOISE_AEAD_RECEIPT = "03892fbc23d3e0ccebca5227ebdfc5fd60ab0b334fcff32e6e338081787a959f"
NOISE_TRANSPORT_RECEIPT = "63c6a564bd085d639852832c5c585e8409dd09a6879bfb2211ae9eb9bd5b9f9c"
NOISE_CODEC_RECEIPT = "489b497a6f1b34986f9b5268400c46df822edd042aec05218ef17db4443602f4"
EXCHANGE_CLIENT = "9a8221bedd845ad6782741666f311cedda633c4be97b3e0227f67802a9ee36e5"


def check_bytes(image, code):
    emitter = code("22fixed_normalized_bytes8admitted")
    placement = code("22fixed_normalized_bytes5place")
    e, p = min(emitter), min(placement)
    calls = {p: {"rdi", "rsi"}}
    public = {"rdi", "rsi", "rcx", "r8"}
    check_placement(placement)
    from check_normalized_byte_values import check as check_byte_values
    check_byte_values(placement, emitter, admitted_path=True)
    block(emitter, e+0x2b, f"""xor %r12d,%r12d
xchg %ax,%ax
cmp %r12,0x8(%rsp)
je {e+0x18d:x}
mov 0x0(%rbp,%r12,4),%r8d""")
    block(emitter, e+0x159, f"""call {p:x}
neg %r14
mov %r14,(%rsp)
and (%rsp),%ebx
add %rbx,%r13
inc %r12
cmp $0xa5,%r12
jne {e+0x30:x}
mov %r13,%rax""")
    audit(image, emitter, public, calls, stop=0x18d)
    audit(image, placement, calls[p], calls, stop=0x105)
    changed = emitter.copy()
    pc = e+0x3b
    changed[pc] = emitter[pc][0], "mov 0x0(%rbp,%r13,4),%r8d"
    try:
        audit(image, changed, public, calls, stop=0x18d)
    except ValueError as error:
        if "data address can differ" not in str(error):
            raise
    else:
        raise AssertionError("accepted a scalar load indexed by private byte count")
    return (caller_instructions(emitter, {0x35:(0,165), 0x175:(164,165)}),
            caller_instructions(placement, {0x43:(0,261), 0xf0:(260,261)}))


def check_dispatch(image, code, select):
    read = code("9v3_prompt12prepare_read")
    resolvers = resolver_slots(image)
    formatter = check_formatter(image, code)
    assert formatter == 6551
    check_utf8_step(code("15in_place_format6finish"),formatter=True)
    check_suffix(specialized(image,code,"12fixed_suffix5place"))
    check_preparation_input(read, select, resolvers)
    outer = frame_layout(read, set())
    inner = frame_layout(select, {0x51c})
    assert len(outer) == 56 and len(inner) == 76
    entry = outer[0xa9]-8
    frame = entry+inner[0x8c]
    assert frame+0xd0 == outer[0xa7]-8 and frame+0xd8 == outer[0xa2]-8
    assert outer[0x77]+0x433+261 == -6*8
    assert outer[0x77]+0x18+261*4 <= outer[0x77]+0x433
    s = min(select)
    block(select,s+0x11,f"""mov %r9,%rbp
mov %r8,0x30(%rsp)
mov %rcx,%r15
mov %rdx,%r14
mov %rsi,%rbx
mov %rdi,%r13
test %rcx,%rcx
je {s+0x3d:x}
lea 0x0(,%r15,4),%rdx
mov %r14,%rdi
xor %esi,%esi""")
    block(select,s+0x3d,f"""mov %r14,0x20(%rsp)
mov 0xd8(%rsp),%r14
mov 0xd0(%rsp),%r12
mov 0x8(%rbx),%rsi
mov 0x10(%rbx),%rdx
cmpl $0x1,(%rbx)
jne {s+0xcc:x}
cmp $0xa5,%rbp
setae %al
cmp $0x105,%r14
sete %cl
test %cl,%al
je {s+0x10a:x}""")
    block(select,s+0xc7,f"jmp {s+0x4eb:x}")
    block(select,s+0x4eb,"shl $0x2,%rbp\nmov 0x30(%rsp),%rdi\nxor %esi,%esi\nmov %rbp,%rdx")
    block(select,s+0x4ff,f"""test %r14,%r14
je {s+0x512:x}
mov %r12,%rdi
xor %esi,%esi
mov %r14,%rdx""")
    block(select,s+0x512,f"""test %r15,%r15
je {s+0x532:x}
cmpb $0x0,0x0(%r13)
je {s+0x532:x}""")
    for offset in (0x37,0x4f9,0x50c):
        slot(select,offset,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    return formatter


def check_added_flow(image, code):
    fill = code("15added_positions4fill")
    added = code("11fixed_added8added_at")
    window = code("11fixed_added6window")
    matches = code("11fixed_added7matches")
    build = code("16segment_schedule5build")
    a, w = min(added), min(window)
    check_fill(fill, check_added_kernels(image, code))
    from check_added_caller_values import check as check_added_values
    check_added_values(code)
    check_build(build)
    check_schedule_rows(build)
    check_added(added, window, resolver_slots(image))
    # check_added binds these exact indirect calls to the libc resolvers.
    resolved = {a+0x2e: "memset", a+0xcc: "memset", w+0x28: "memcpy"}
    signatures = {min(added): {"rdi","rsi","rdx"}, w: {"rdi","rsi","rdx","rcx"},
                  min(matches): {"rdi","rdx","rcx"}, "memcpy": {"rdi","rsi","rdx"},
                  "memset": {"rdi","rsi","rdx"}}
    # RBP enumerates the 26 literal IDs from 151668 down through 151643.
    # check_added_kernels pins both columns in these rows to the model.
    block(added,a+0x45,"mov $0x25074,%ebp")
    block(added,a+0x86,f"""lea -0x1(%rbp),%rax
inc %rbp
cmp $0x2505c,%rbp
mov %rax,%rbp
jbe {a+0xbd:x}""")
    preserved(added,0x5a,0xbd,"r15")
    preserved(added,0x4a,0x86,"rbp")
    preserved(added,0x99,0xbd,"rbp")
    public_loads = {a+0x99: "mov (%r15,%rbp,4),%edx",
                    a+0x9d: "mov 0x4(%r15,%rbp,4),%r12d"}
    audit(image,fill,{"rdi","rsi","rcx"},signatures,stop=0x90)
    audit(image,added,signatures[a],signatures,resolved_calls=resolved,
          public_loads=public_loads,forget_stack_at=(w,"memset"))
    end, = (nxt for nxt, op in window.values() if op == "ret")
    audit(image,window,signatures[w],signatures,stop=end-w,
          resolved_calls=resolved,forget_stack_at=("memcpy",))
    audit(image,matches,signatures[min(matches)],{})
    audit(image,build,{"rdi","rdx"},{})
    # A secret-dependent early exit in the literal comparison changes the
    # trace even when the matching bytes and returned token stay identical.
    m = min(matches)
    block(matches,m+0x12,"cmp $0x4,%rcx")
    changed = matches.copy()
    changed[m+0x12] = matches[m+0x12][0], "cmp $0x4,%rsi"
    try:
        audit(image,changed,signatures[m],{})
    except ValueError as error:
        if "branch condition can differ" not in str(error):
            raise
    else:
        raise AssertionError("accepted an added-token branch on the private remaining length")


def normalization_instructions(code, ordering_caller):
    pack = code("19decomposition_batch4pack")
    scan = code("18decomposition_scan4scan")
    batch = code("19decomposition_batch8scan_all")
    classes = code("14combining_scan6lookup")
    insert = code("11fixed_order6insert")
    search = code("16composition_scan6lookup")
    pair = code("16composition_scan4pair")
    store = code("17fixed_composition5store")
    rounds = code("17fixed_composition7bounded")
    # All trip counts come from the checked fixed buffers and table
    # extents. A fully traversed binary tree with n rows has n+1 leaves.
    pack_cost = instruction_count(pack,{0x235:(32,33)},{})
    scan_cost = instruction_count(scan,{0x72:(2059,2060)},{})
    batch_cost = instruction_count(batch,{0x39:(132,133)},{min(scan):scan_cost})
    leaves = instruction_count(classes,{0x13:(1,1)},{})
    nodes = instruction_count(classes,{0x13:(0,1),0x2a:(0,1)},{min(classes):0})
    class_cost = 811*leaves + 810*nodes
    insert_cost = instruction_count(insert,{0x60:(164,165),0xd0:(164,165)},{})
    # The ordering replay checks one pack, one batch and 532 pairs.
    # Its four fixed-size libc fills are counted as call instructions.
    ordering = ordering_caller + pack_cost + batch_cost + 532*(class_cost+insert_cost)
    leaves = instruction_count(search,{0x14:(0,1)},{})
    nodes = instruction_count(search,{0x14:(1,1),0x40:(0,1),0x4d:(0,1),0x5f:(0,1)},
                              {min(search):0})
    pair_cost = instruction_count(pair,{}, {min(search):941*leaves + 940*nodes})
    store_cost = instruction_count(store,{0x23:(0,165),0x7a:(164,165)},{})
    composition = instruction_count(rounds,{0x45:(0,165),0x178:(164,165)},
                                    {min(classes):class_cost,min(pair):pair_cost,min(store):store_cost})
    return ordering, composition


def check_decomposition_flow(image, code):
    pack = code("19decomposition_batch4pack")
    scan = code("18decomposition_scan4scan")
    batch = code("19decomposition_batch8scan_all")
    # The scalar value and the live byte length can differ. Buffer bases
    # and the address of the same pinned table agree across both runs.
    signature = {min(scan): {"rdi", "rdx"}}
    audit(image, pack, {"rdi", "rdx"}, {})
    audit(image, scan, signature[min(scan)], {})
    audit(image, batch, {"rdi"}, signature)
    changed = scan.copy()
    pc = min(scan) + 0x26
    block(scan, pc, "cmp %esi,-0x8(%rdi,%rax,1)")
    changed[pc] = scan[pc][0], "cmp %esi,-0x8(%rdi,%rsi,1)"
    try:
        audit(image, changed, signature[min(scan)], {})
    except ValueError as error:
        if "data address can differ" not in str(error):
            raise
    else:
        raise AssertionError("accepted a decomposition table read indexed by its private scalar")


def check(path, *, direct_framed=False, uniform_qualification=False, uniform_unpack=False, uniform_exchange=False, uniform_decode=False, allocation_free_withheld=False, common_refusal=False):
    uniform_decode = uniform_decode or allocation_free_withheld or common_refusal
    uniform_exchange = uniform_exchange or uniform_decode
    uniform_unpack = uniform_unpack or uniform_exchange
    pins = QUALIFICATION_CANDIDATE if uniform_qualification else CANDIDATE
    if direct_framed and path.name == "nitro-framed-client":
        from check_genuine_frame import DIRECT_CLIENT
        digest = DIRECT_CLIENT
    else:
        digest = (UNPACK_CANDIDATE if uniform_unpack else pins)[path.name]
    if uniform_exchange and path.name == "nitro-client":
        digest = EXCHANGE_CLIENT
        if uniform_decode:
            from check_uniform_decode import CLIENT
            digest = CLIENT
            if allocation_free_withheld:
                from check_allocation_free_withheld import CLIENT as withheld_client
                digest = withheld_client
            if common_refusal:
                from check_common_refusal import CLIENT as common_client
                digest = common_client
    image = Image(path, digest)
    code = symbols(image)
    opts = {}
    if (uniform_qualification or uniform_unpack) and path.name == "nitro-client":
        from check_uniform_qualification import check_checkpoint_publication
        from check_uniform_header import check_header
        check_header(image, fixed_unpack=uniform_unpack)
        if uniform_unpack:
            from check_uniform_unpack import check_unpack
            check_unpack(image)
        if uniform_exchange:
            from check_uniform_exchange_entry import check_entries
            from check_uniform_exchange_publication import check_checkpoint_publication
            if uniform_decode:
                from functools import partial
                from check_uniform_decode import check_checkpoint_publication
                check_entries = partial(check_entries,uniform_decode=True)
                if allocation_free_withheld:
                    check_checkpoint_publication = partial(check_checkpoint_publication,allocation_free_withheld=True)
                if common_refusal:
                    check_checkpoint_publication = partial(check_checkpoint_publication,common_refusal=True)
            opts["client_entries"] = check_entries
        opts["publication_check"] = check_checkpoint_publication
    if direct_framed and path.name == "nitro-framed-client":
        from check_chacha_count import check as check_chacha_count
        from check_framed_tokenizer import check_entries
        from check_poly1305_count import check_enrolled
        from check_poly1305_schedule import check_enrolled as check_poly1305_schedule
        check_enrolled(image.path,"client")
        check_poly1305_schedule(image.path,"client")
        from check_chacha_payload_count import check_enrolled as check_chacha_payload
        check_chacha_payload(image.path,"client")
        from check_detached_aead_count import check_enrolled as check_detached
        check_detached(image.path,"client")
        from check_noise_transport_count import check_enrolled as check_transport
        check_transport(image.path,"client",NOISE_TRANSPORT_RECEIPT,NOISE_AEAD_RECEIPT)
        from check_transport_codec_count import check_enrolled as check_codec
        check_codec(image.path,"client",NOISE_CODEC_RECEIPT)
        check_chacha_count(image)
        opts["client_entries"] = check_entries
    record = check_records(image, code, prove_utf8=True, **opts)
    count = check_tokenizer_body(image, code, record, direct_framed=direct_framed)
    print(f"{path.name} {digest} completed {count} ordering caller instructions")
    return count


def check_tokenizer_body(image, code, record, *, direct_framed):
    """Count preparation starting at the checked record normalizer."""
    path = image.path
    assert record == 7416
    order = specialized(image, code, "13ordered_batch8admitted")
    select = specialized(image, code, "15encode_selected")
    formatter = check_dispatch(image, code, select)
    compose = specialized(image, code, "17fixed_composition7bounded")
    join = code("13byte_emission15encode_composed")
    block(select, min(select)+0x7b, f"""mov %rsi,%rdi
mov %rdx,%rsi
mov 0x30(%rsp),%rbx
mov %rbx,%rdx
mov %rbp,%rcx
call {min(order):x}
mov %rbx,%rdi
mov %rbp,%rsi
mov %rax,%rdx
call {min(compose):x}
mov %r15,0x8(%rsp)
mov 0x20(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov %r12,%r8
call {min(join):x}""")
    targets = (min(code("19decomposition_batch4pack")),
               min(code("19decomposition_batch8scan_all")),
               min(specialized(image, code, "14combining_scan6lookup")),
               check_insert(path))
    count = check_trace(image, order, *targets, admitted=True)
    # Replace the public copy bound with the private scalar count.
    pc = min(order) + 0x233
    block(order, pc, "cmp %rcx,%rax")
    changed = order.copy()
    changed[pc] = order[pc][0], "cmp %r13,%rax"
    try:
        check_trace(image, changed, *targets, admitted=True)
    except AssertionError as error:
        assert error.args == ((0x236, f"jne {min(order)+0x210:x}"),)
    else:
        raise ValueError("accepted copy loop driven by a private scalar count")
    assert count == 13781

    def kernel(suffix):
        return specialized(image, code, suffix)

    classes = kernel("14combining_scan6lookup")
    check_pack(path, order, check_borrowed_scan(image, indexed=True), True)
    check_decomposition_flow(image, code)
    from check_decomposition_values import check as check_decomposition_values
    check_decomposition_values(kernel("18decomposition_scan4scan"))
    from check_scalar_pack_values import check as check_scalar_pack
    check_scalar_pack(image, kernel("19decomposition_batch4pack"))
    check_classes(image, classes)
    check_combining_values(classes)
    from check_ordering_values import check as check_ordering_values
    check_ordering_values(image, kernel)
    check_rounds(path, image, min(classes), fixed_record=True, rounds=compose)
    check_composition_flow(image, kernel, classes)
    from check_composition_values import check as check_composition_values
    check_composition_values(kernel)
    audit(image,kernel("11fixed_order6insert"),{"rdi"},{})
    ordering, composition = normalization_instructions(kernel, count)
    assert (ordering, composition) == (40_001_174, 24_081_445)
    emission_count = check_emission(image, kernel, join, admitted=True)
    assert emission_count == 3534
    check_category_kernels(image, kernel)
    check_category_values(kernel)
    check_piece_row_value(kernel("11fixed_pieceNt.*4Full2at"))
    category = category_instructions(kernel)
    assert category == 22823122
    check_added_flow(image, kernel)
    reduction, stores, serializer = check_reduction(image, kernel)
    check_table_values(image, kernel)
    check_store_values(kernel)
    check_choose_values(image, kernel)
    check_compact_values(image, kernel)
    check_reducer_rows(image, kernel)
    check_slots(image, kernel("19record_piece_merges9write_ids"))
    local, packed = check_packing(image, kernel, stores)
    assert (local, packed, reduction, serializer) == (39711, 28679502, 12306838201, 1381)
    assert check_libc(image) == (13, 12)
    emitter_count, placement_count = check_bytes(image, code)
    if direct_framed:
        from check_tokenizer_instruction_count import tokenizer_instructions
        from check_tokenizer_libc_schedule import check as check_tokenizer_libc_schedule
        read = code("9v3_prompt12prepare_read")
        libc_schedule = check_tokenizer_libc_schedule(image, kernel, read, select)
        subtotal = tokenizer_instructions(
            kernel, read, select, libc_calls=len(libc_schedule), record=record, formatter=formatter,
            ordering=ordering, composition=composition, emission=emission_count, emitter=emitter_count,
            placement=placement_count, category=category, packing=packed, reduction=reduction,
            serializer=serializer,
        )
        assert subtotal == 12_430_470_217
        print(f"Canonical tokenizer {subtotal:,} instructions plus {len(libc_schedule)} linked libc bodies")
    print("Ordering 40,001,174 instructions excluding libc bodies, composition 24,081,445")
    print(f"UTF-8 emitter {emitter_count} caller instructions, {placement_count} per placement")
    return count


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target", type=Path)
    profile = cli.add_mutually_exclusive_group()
    profile.add_argument("--uniform-qualification", action="store_true")
    profile.add_argument("--uniform-unpack", action="store_true")
    profile.add_argument("--uniform-exchange", action="store_true")
    profile.add_argument("--uniform-decode", action="store_true")
    profile.add_argument("--allocation-free-withheld",action="store_true")
    profile.add_argument("--common-refusal",action="store_true")
    profile.add_argument("--direct-framed-client", action="store_true",
                         help="check the v4 framed client tokenizer in the given ELF")
    args = cli.parse_args()
    if args.direct_framed_client:
        if args.target.name != "nitro-framed-client":
            cli.error("expected the enrolled nitro-framed-client ELF")
        check(args.target, direct_framed=True)
        raise SystemExit(0)
    args.uniform_decode |= args.allocation_free_withheld or args.common_refusal
    gnu = args.target/"x86_64-unknown-linux-gnu/release"
    updated_unpack = args.uniform_unpack or args.uniform_exchange or args.uniform_decode
    if updated_unpack or args.uniform_qualification:
        from check_uniform_header import check_header
        service = args.target/"x86_64-unknown-linux-musl/release/nitro-service"
        service_digest = UNPACK_SERVICE if updated_unpack else "4bf56e84677cec8a3532b20a7e5201422e3faa53eddbeae2697d3c489f933cc2"
        image = Image(service, service_digest)
        check_header(image, fixed_unpack=updated_unpack)
        if updated_unpack:
            from check_uniform_unpack import check_unpack
            check_unpack(image)
        if args.uniform_exchange or args.uniform_decode:
            from check_exchange_service import check as check_exchange_service
            from check_poly1305_count import check_enrolled
            check_exchange_service(image)
            from check_poly1305_schedule import check_enrolled as check_poly1305_schedule
            check_enrolled(image.path,"service")
            check_poly1305_schedule(image.path,"service")
            from check_chacha_payload_count import check_enrolled as check_chacha_payload
            check_chacha_payload(image.path,"service")
            from check_detached_aead_count import check_enrolled as check_detached
            check_detached(image.path,"service")
            from check_noise_transport_count import check_enrolled as check_transport
            check_transport(image.path,"service",NOISE_TRANSPORT_RECEIPT,NOISE_AEAD_RECEIPT)
            from check_transport_codec_count import check_enrolled as check_codec
            check_codec(image.path,"service",NOISE_CODEC_RECEIPT)
    for name in CANDIDATE:
        check(gnu/name, uniform_qualification=args.uniform_qualification, uniform_unpack=args.uniform_unpack, uniform_exchange=args.uniform_exchange, uniform_decode=args.uniform_decode, allocation_free_withheld=args.allocation_free_withheld, common_refusal=args.common_refusal)
    ordinary = gnu/"examples/v3_private_record"
    pin = json.loads(Path(__file__).with_name(MEASURED_IMAGES[FIXED_POSITION_RECIPIENT]).read_bytes())["reference"]
    assert digest_size(ordinary) == (pin["sha256"], pin["bytes"])
    check_mailbox(gnu/"mailbox-encode", ordinary)
    check_envelopes(gnu/"v3-verified-recipient", ordinary)
    print("Verified recipient envelopes matched the pinned ordinary encoder")
