"""Bind the V2 client's public P-384 parameters and method dispatch to its linked ELF."""
import json
from pathlib import Path
import struct
import subprocess

import dispatch as prior

ROOT = Path(__file__).resolve().parents[2]


def check(image, solver):
    profiles = json.loads((ROOT / "experiments/arm64-client/profiles.json").read_text())["builds"]
    profile, = [p["elf"] for p in profiles if p["source_revision"] == prior.REV]
    names = {key: profile["functions"][key]["symbol"] for key in ("nitro_verify_signature", "openssl_verify")}
    names.update({name: name for name in (
        "EC_GROUP_new_by_curve_name", "EC_GROUP_new_by_curve_name_ex", "EC_GROUP_new_curve_GFp",
        "ossl_ec_group_new_ex", "EC_GFp_mont_method", "ossl_ec_key_new_method_int", "EC_KEY_new",
        "EC_KEY_set_group", "EC_KEY_set_public_key", "EC_GROUP_dup", "ECDSA_do_verify",
        "ossl_ecdsa_verify_sig", "ossl_ecdsa_simple_verify_sig")})
    names.update(rust_curve="_RNvMs0_NtCsckiUE2L5j3S_7openssl2ecNtB5_7EcGroup15from_curve_name",
                 rust_key="_RNvMsb_NtCsckiUE2L5j3S_7openssl2ecINtB5_5EcKeyNtNtB7_4pkey6PublicE15from_public_key",
                 init="_RNvNtCs5K4bC0KDNye_11openssl_sys7openssl4init")
    elf = prior.integration.native.elf
    symbols, _ = elf.machine.symbols(image)
    functions = {}
    for label, name in names.items():
        row, = [s for s in symbols if s["symbol"] == name]
        pc = row["address"]
        functions[label] = pc, elf._linked_data(image, pc, row["size"], 5)

    def words(label, pc, expected):
        prior.words(functions[label], pc, expected)

    def call(label, pc, callee):
        prior.bl(functions[label], pc, functions[callee][0])

    # ADRP followed by an unshifted 64-bit ADD or an unsigned-offset 64-bit
    # LDR. Check the operation and both registers before using its immediate.
    def address(label, page_pc, use_pc, reg, load=False):
        body = functions[label]
        page = prior.adr(body, page_pc, reg, page=True)
        ins = prior.word(body, use_pc)
        opcode = 0xf9400000 if load else 0x91000000
        prior.must((ins & 0xffc003ff) == (opcode | (reg << 5) | reg), "unexpected address materialization")
        return page + ((ins >> 10) & 4095) * (8 if load else 1)

    words("nitro_verify_signature", 0x38f43c, "52805960")
    call("nitro_verify_signature", 0x38f440, "rust_curve")
    words("rust_curve", 0x3913c4, "2a0003f4 aa0803f3")
    call("rust_curve", 0x3913cc, "init")
    words("rust_curve", 0x3913d0, "2a1403e0")
    call("rust_curve", 0x3913d4, "EC_GROUP_new_by_curve_name")
    words("EC_GROUP_new_by_curve_name", 0x3c0a68, "2a0003e2 aa1f03e0 aa1f03e1 17fffea7")
    curve, body = "EC_GROUP_new_by_curve_name_ex", functions["EC_GROUP_new_by_curve_name_ex"]
    prior.must(body[0] == 0x3c0510, "unexpected curve entry")
    words(curve, 0x3c0530, "2a0203f3 7100045f 5400246b")
    first = address(curve, 0x3c053c, 0x3c0540, 8) - 8
    words(curve, 0x3c0544, "52800a49 b85f810a 6b13015f 540000a0 f1000529 91008108 54ffff61 14000119 a9406d14")
    count = (prior.word(body, 0x3c0544) >> 5) & 65535
    stride = (prior.word(body, 0x3c0558) >> 10) & 4095
    prior.must((count, stride) == (82, 32), "different table search")
    rows = list(struct.iter_unpack("<I4x3Q", prior.relro(image, first, count * stride)))
    index = next(i for i, row in enumerate(rows) if row[0] == prior.NID)
    _, params, custom, _ = rows[index]
    prior.must(index == 11 and custom == 0, "different curve or custom method")
    packed = elf._linked_data(image, params, 324, 4)
    prior.must(struct.unpack_from("<4I", packed) == (406, 20, 48, 1), "unexpected domain header")
    prior.must(packed[36:] == b"".join(n.to_bytes(48, "big") for n in
               (prior.P, prior.P-3, prior.B, prior.GX, prior.GY, prior.N)), "different P-384 domain")
    for pc, ops in ((0x3c0590, "6940de95 9100429a b81ec3a9 b400051b"),
                    (0x3c063c, "aa1f03f8 1400000f"), (0x3c06cc, "b4000578"),
                    (0x3c0778, "b9400288 aa1603e0 7106591f 540001a1 f94013e1 f94007e2 aa1c03e3")):
        words(curve, pc, ops)
    for label, pc, callee in (
        ("nitro_verify_signature", 0x38f624, "rust_key"), ("rust_key", 0x3917f4, "EC_KEY_new"),
        ("rust_key", 0x391804, "EC_KEY_set_group"), ("rust_key", 0x39181c, "EC_KEY_set_public_key"),
        ("EC_KEY_set_group", 0x3c5884, "EC_GROUP_dup"), ("EC_GROUP_dup", 0x3c6880, "ossl_ec_group_new_ex"),
        (curve, 0x3c0794, "EC_GROUP_new_curve_GFp"),
        ("EC_GROUP_new_curve_GFp", 0x3c0e04, "EC_GFp_mont_method"),
        ("EC_GROUP_new_curve_GFp", 0x3c0e1c, "ossl_ec_group_new_ex"),
        ("nitro_verify_signature", 0x38f768, "openssl_verify"), ("openssl_verify", 0x38f13c, "ECDSA_do_verify")):
        call(label, pc, callee)
    words("openssl_verify", 0x38f128, "aa0103e8 aa0003f3 aa0203e0 52800601 aa0803e2")
    words("EC_KEY_new", 0x3c4c8c, "aa1f03e0 aa1f03e1 aa1f03e2 14000491")
    slot = address("ossl_ec_key_new_method_int", 0x3c5f40, 0x3c5f4c, 8, load=True)
    words("ossl_ec_key_new_method_int", 0x3c5f50, "52800100 aa1303e1 b9001276 f9000268")
    key_method, = struct.unpack("<Q", elf._linked_data(image, slot, 8, 6))
    group_method = address("EC_GFp_mont_method", 0x3cc5c8, 0x3cc5cc, 0)
    words("EC_GFp_mont_method", 0x3cc5d0, "d65f03c0")
    words("ossl_ec_group_new_ex", 0x3c6120, "aa0203f3")
    words("ossl_ec_group_new_ex", 0x3c617c, "f9000013")
    words("EC_GROUP_dup", 0x3c687c, "f9400262")
    words("EC_KEY_set_group", 0x3c5888, "f9000e60")
    gate = functions["ECDSA_do_verify"]
    inner = functions["ossl_ecdsa_verify_sig"]
    target = functions["ossl_ecdsa_simple_verify_sig"][0]
    prior.must(struct.unpack("<Q", prior.relro(image, key_method+112, 8))[0] == inner[0], "key callback")
    prior.must(struct.unpack("<Q", prior.relro(image, group_method+392, 8))[0] == target, "group callback")

    # Interpret both original tail dispatches. The second starts with the
    # precise register file left by the first. Discharge the implications
    # for arbitrary memory satisfying the default-object premises.
    null1, dest1, regs = prior.steps(gate, gate[0]+16)
    null2, dest2, final = prior.steps(inner, inner[0]+20, regs)
    load, bv = prior.load, prior.bv
    clauses = [(load("x3"), key_method), (load(load("x3",24)), group_method),
               (load(bv(key_method),112), inner[0]), (load(bv(group_method),392), target)]
    script = "(set-logic QF_UFBV)\n(declare-fun mem ((_ BitVec 64)) (_ BitVec 64))\n"
    script += "".join(f"(declare-const x{i} (_ BitVec 64))\n" for i in range(31))
    script += "".join(f"(assert (= {expr} {bv(value)}))\n" for expr, value in clauses)
    preserved = " ".join(f"(= {final[i]} x{i})" for i in range(31) if i not in (4,8))
    goal = f"(and (not {null1}) (not {null2}) (= {dest1} {bv(inner[0])}) (= {dest2} {bv(target)}) {preserved})"
    result = subprocess.run([solver, "-in"], input=script + f"(check-sat)\n(assert (not {goal}))\n(check-sat)\n",
                            check=True, capture_output=True, text=True, timeout=30)
    prior.must(result.stdout.split() == ["sat", "unsat"] and not result.stderr, "default dispatch theorem")
    return {k: hex(v) for k, v in dict(curve_list=first, parameters=params, default_slot=slot,
                                        key_method=key_method, group_method=group_method, callback=target).items()}
