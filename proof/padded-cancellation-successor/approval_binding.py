"""Check the measured ARM64 preimage constructors and approval operands."""
import argparse
import hashlib
import json
from pathlib import Path
from runpy import run_path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def verify(snapshot, data, symbol, disassemble, sequence, loads, function_graph):
    segments = list(loads(data))

    def literal(pc, size):
        [part] = [data[pc-base:pc-base+size] for base, (flags, data, _) in segments
                  if flags & 4 and not flags & 2 and base <= pc <= base + len(data) - size]
        return part

    def asm(text):
        return [(op, args) for op, _, args in
                (line.strip().partition(" ") for line in text.strip().splitlines())]

    def complete(name, text):
        pc, size = symbol("confined_boundary::preimage::" + name, exact=True)
        expected = asm(text)
        if size != 4*len(expected):
            raise ValueError(f"incomplete preimage routine: {name}")
        sequence(disassemble(snapshot, pc, size), 0, *expected)
        return pc

    def address(pc):
        return f"#{pc:#x}"

    noise = b"Noise_NK_25519_ChaChaPoly_SHA256"
    dep_domain = literal(0x201380, 16) + literal(0x201098, 8) + b"ity/v1\0"
    binding_domain = b"".join(literal(0x201000 + n, 16) for n in (1088, 1024, 1328, 544)) + b"6"
    config_domain = literal(0x3105e0, 64) + b"a\0"
    config_suite = literal(0x201350, 16) + literal(0x2014e0, 16)
    if (dep_domain != b"zdr-tee/deployment-identity/v1\0"
            or binding_domain != b"confined-tee/attested-channel/v1\0" + noise
            or config_domain != b"confined-tee/config/padded-v1\0one-request\0no-resume\0no-early-data\0"
            or config_suite != noise):
        raise ValueError("wrong preimage domain or suite in ELF")
    deployment = complete("deployment", """
        ldp q0, q1, [x0, #96]
        adrp x9, #0x201000
        ldr q2, [x9, #896]
        adrp x9, #0x201000
        stp q0, q1, [sp, #-32]!
        ldr d0, [x9, #152]
        mov w9, #0x7469
        mov w10, #0x3176
        movk w9, #0x2f79, lsl #16
        str q2, [x8]
        str d0, [x8, #16]
        ldp q1, q0, [x0]
        str w9, [x8, #24]
        strh w10, [x8, #28]
        stur q1, [x8, #31]
        stur q0, [x8, #47]
        ldp q1, q0, [x0, #32]
        strb wzr, [x8, #30]
        stur q1, [x8, #63]
        stur q0, [x8, #79]
        ldp q1, q0, [x0, #64]
        stur q1, [x8, #95]
        stur q0, [x8, #111]
        ldp q1, q0, [sp]
        stur q1, [x8, #127]
        stur q0, [x8, #143]
        add sp, sp, #0x20
        ret
    """)
    configuration = complete("configuration", """
        adrp x9, #0x310000
        add x9, x9, #0x5e0
        mov w10, #0x61
        ldp q0, q1, [x9]
        strh w10, [x8, #64]
        lsr w10, w0, #16
        lsr w11, w0, #8
        strb w0, [x8, #101]
        strb w1, [x8, #105]
        stp q0, q1, [x8]
        ldp q2, q0, [x9, #32]
        adrp x9, #0x201000
        strb w10, [x8, #99]
        lsr w10, w1, #16
        ldr q1, [x9, #848]
        adrp x9, #0x201000
        strb w11, [x8, #100]
        stp q2, q0, [x8, #32]
        ldr q0, [x9, #1248]
        lsr w9, w0, #24
        lsr w11, w1, #8
        stur q1, [x8, #66]
        strb w9, [x8, #98]
        lsr w9, w1, #24
        stur q0, [x8, #82]
        strb w9, [x8, #102]
        strb w10, [x8, #103]
        strb w11, [x8, #104]
        ret
    """)
    binding = complete("binding", """
        sub sp, sp, #0x20
        adrp x9, #0x201000
        adrp x10, #0x201000
        ldr q0, [x9, #1088]
        adrp x9, #0x201000
        ldr q1, [x9, #1024]
        mov w9, #0x36
        strb w9, [x8, #64]
        adrp x9, #0x201000
        stp q0, q1, [x8]
        ldr q0, [x10, #1328]
        ldr q2, [x9, #544]
        stp q0, q2, [x8, #32]
        ldp q1, q0, [x0]
        stur q1, [x8, #65]
        stur q0, [x8, #81]
        ldp q1, q0, [x1]
        stur q1, [x8, #97]
        ldp q1, q2, [x2]
        stur q0, [x8, #113]
        stur q1, [x8, #129]
        stur q2, [x8, #145]
        add sp, sp, #0x20
        ret
    """)
    conn = symbol("confined_nitro::protocol::connect_nitro::<", "TcpStream")
    ops = disassemble(snapshot, *conn)
    sha = address(symbol("<confined_tee::channel::NoiseInitiator as ", ">::sha256")[0])
    authority = address(symbol("<confined_boundary::nitro_client::Attested<", ">::verify_evidence")[0])
    policy = address(symbol("confined_boundary::policy::check",exact=True)[0])
    build = address(symbol("<confined_tee::channel::NoiseInitiator as ", ">::build_initiator")[0])
    start = address(symbol("<confined_tee::channel::ClientStart>::new", exact=True)[0])
    decode = address(symbol("confined_boundary::offer::decode", exact=True)[0])
    entry = 0x3a04f8
    decode_setup = 0x3a06b4
    prepare = 0x3a0798
    reject = address(0x3a0680)
    sequence(ops, entry-conn[0], *asm(f"""
        add x8, sp, #0x128
        mov x0, x2
        mov x1, x3
        bl {start}
        ldr x8, [sp, #296]
        cbz x8, {address(0x3a0688)}
        add x25, sp, #0x128
        ldr x9, [sp, #304]
        ldp q0, q1, [x25, #16]
        stp x8, x9, [sp, #48]
        ldp x8, x9, [x20, #32]
        stp q0, q1, [sp, #16]
    """))
    # The decoder's result supplies the evidence slice, key, four deployment
    # digests and both caps. The inlined code makes distinct copies of those
    # fields before reusing its result slot for authenticated claims.
    sequence(ops, decode_setup-conn[0], *asm(f"""
        movi v0.2d, #0x0
        add x8, sp, #0xc80
        mov x0, x20
        mov x1, x21
        stp q0, q0, [sp, #256]
        str q0, [sp, #240]
        bl {decode}
        ldr x23, [sp, #3200]
        cbz x23, {reject}
        ldr q0, [sp, #3216]
        ldr q2, [sp, #3232]
        ldr q1, [sp, #3312]
        ldr w22, [sp, #3380]
        ldr w21, [sp, #3376]
        ldr q3, [sp, #3232]
        str q0, [sp, #1424]
        ldr q0, [sp, #3344]
        ldr q4, [sp, #3216]
        sub w9, w22, #0x1
        sub w8, w21, #0x1
        str q2, [sp, #1440]
        cmp w9, #0xf, lsl #12
        mov w9, #0xf000
        ldr q2, [sp, #3328]
        str q1, [sp, #1360]
        ccmp w8, w9, #0x2, cc
        ldr q1, [sp, #3248]
        str q2, [sp, #1376]
        ldr q2, [sp, #3360]
        ldr q5, [sp, #3328]
        str q0, [sp, #1392]
        ldr q0, [sp, #3264]
        ldr q6, [sp, #3312]
        ldr q7, [sp, #3360]
        ldr q16, [sp, #3344]
        str q2, [sp, #1408]
        ldr q2, [sp, #3280]
        ldr q17, [sp, #3248]
        ldr q18, [sp, #3264]
        str q1, [sp, #1296]
        ldr q1, [sp, #3280]
        ldr q19, [sp, #3296]
        str q0, [sp, #1312]
        ldr q0, [sp, #3296]
        ldr x24, [sp, #3208]
        str q2, [sp, #1328]
        str q0, [sp, #1344]
        stp q4, q3, [x25, #720]
        stp q17, q18, [x25, #752]
        stp q1, q19, [x25, #784]
        stp q6, q5, [x25, #816]
        stp q16, q7, [x25, #848]
        str x23, [sp, #1000]
        str x24, [sp, #1008]
        str w21, [sp, #1176]
        str w22, [sp, #1180]
        b.hs {reject}
    """))
    sequence(ops, prepare-conn[0], *asm(f"""
        add x8, sp, #0x5b6
        mov w0, w21
        mov w1, w22
        bl {address(configuration)}
        add x8, sp, #0x620
        add x0, sp, #0x5b6
        mov w1, #0x6a
        bl {sha}
    """))
    for i in range(32):
        sequence(ops, prepare-conn[0]+32+16*i,
                 ("ldrb", f"w8, [sp, #{1568 + i}]"),
                 ("ldrb", f"w9, [sp, #{1144 + i}]"),
                 ("cmp", "w8, w9"), ("b.ne", reject))
    sequence(ops, 0x3a09b8-conn[0], *asm(f"""
        add x25, sp, #0x3e8
        add x8, sp, #0x641
        add x0, x25, #0x30
        bl {address(deployment)}
        add x8, sp, #0x6e0
        add x0, sp, #0x641
        mov w1, #0x9f
        bl {sha}
        add x8, sp, #0x700
        add x0, sp, #0x10
        add x1, x25, #0x10
        add x2, sp, #0x6e0
        bl {address(binding)}
        add x8, sp, #0x7b0
        add x0, sp, #0x700
        mov w1, #0xa1
        bl {sha}
        add x8, sp, #0xc80
        add x0, sp, #0x30
        mov x1, x23
        mov x2, x24
        bl {authority}
        ldr x8, [sp, #3200]
        cmn x8, #0x1
        b.eq #0x3a0680
        ldr q0, [sp, #3216]
        ldr q1, [sp, #3200]
        add x9, sp, #0x6d9
        ldr q2, [sp, #3264]
        ldr x8, [sp, #3280]
        add x23, sp, #0x7d0
        str q0, [sp, #2016]
        ldr q0, [sp, #3232]
        add x0, sp, #0xc0
        str q1, [sp, #2000]
        ldr q1, [sp, #3248]
        add x1, x25, #0x30
        str q2, [sp, #2064]
        add x2, sp, #0xc80
        add x3, sp, #0x7b0
        str q0, [sp, #2032]
        str q1, [sp, #2048]
        ldr x10, [sp, #2040]
        ldur q0, [x9, #255]
        ldr x9, [sp, #2032]
        str x8, [sp, #2080]
        str x10, [sp, #3224]
        add x10, sp, #0xbaa
        str x9, [sp, #3216]
        ubfx x9, x8, #16, #8
        sturh w8, [x10, #255]
        add x8, x23, #0x30
        str q0, [sp, #3200]
        strb w9, [sp, #3240]
        str x8, [sp, #3232]
        bl {policy}
        mov w8, #0xff
        bics wzr, w8, w0
        b.ne #0x3a0af0
        add x8, sp, #0xc80
        add x0, sp, #0x30
        add x1, x25, #0x10
        add x2, sp, #0x7b0
        bl {build}
    """))

    # Every path to initiator construction enters the decode block and takes
    # the required fall-through edges from decode through the policy decision.
    graph, reachable = function_graph(data, conn)
    origin = conn[0]
    last = 0x3a0ab4-origin
    nonce_copy = 0x3a0524-origin
    reads = reachable(graph, 0)
    for required in (nonce_copy, decode_setup-origin):
        if last not in reads or last in reachable({**graph, required: []}, 0):
            raise ValueError("initiator construction bypassed approval inputs")
    chain = [range(entry-origin+4, nonce_copy+1, 4), range(decode_setup-origin+4, last+1, 4)]
    incoming = {node: [] for part in chain for node in part}
    for previous, targets in graph.items():
        for target in targets:
            if target in incoming:
                incoming[target].append(previous)
    if any(previous != [node-4] for node, previous in incoming.items()):
        raise ValueError("alternate entry to the approval operand sequence")
    if [offset for offset in range(0x3a0528-origin, prepare-origin, 4)
            if "x25" in ops[offset][1]] != list(range(0x3a0770-origin, 0x3a0784-origin, 4)):
        raise ValueError("unexpected offer copy base before configuration")

    return {
        "configuration_preimage_bytes": 106,
        "configuration_digest_bytes": 32,
        "deployment_preimage_bytes": 159,
        "binding_preimage_bytes": 161,
        "deployment_fields_stack_offset": 1048,
        "responder_key_stack_offset": 1016,
        "expected_binding_stack_offset": 1968,
        "claims_binding_copy_stack_offset": 2048,
        "offer_decoder_pc": decode.removeprefix("#"),
        "initiator_call_pc": hex(origin+last),
    }


def check(client):
    io = run_path(str(HERE / "check_io.py"))
    root = io["ROOT"]
    selection = run_path(str(io["CLIENT_RESTORE"]))
    data = client.read_bytes()
    selection["check_client"](data)
    loads = run_path(str(io["MACHINE"]))["loads"]
    with tempfile.TemporaryDirectory() as directory:
        snapshot = Path(directory) / "client"
        snapshot.write_bytes(data)
        symbol, _ = io["symbols"](snapshot)
        result = verify(snapshot, data, symbol, io["disassemble"], io["sequence"],
                        loads, io["function_graph"])
    sources = (
        Path(__file__).resolve(), HERE / "check_io.py", io["CLIENT_RESTORE"], io["MACHINE"],
        io["GRAPH"], io["MODEL"], io["VALIDATOR"],
        HERE.parent / "padded-profile-binding/stage.py", root / "tee/boundary/src/preimage.rs",
        root / "tee/boundary/src/client.rs",
    )
    return {
        "client_sha256": selection["ELF_SHA"],
        "objdump": subprocess.check_output(["objdump", "--version"], text=True).splitlines()[0],
        "approval_binding": result,
        "inputs_sha256": {str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in sources},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    print(json.dumps(check(parser.parse_args().client), indent=2, sort_keys=True))
