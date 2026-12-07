#!/usr/bin/env python3
"""Check the frozen Nitro client's secp384r1 selection and both ECDSA tail calls."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "client-entropy"))
from check_rng import CLIENT, REV, adr, bl, integration, must, words
from transition import branch, bv, word

NID = 715
CURVE_LIST = 0x58fae8
PARAMS = 0x23b3dc
KEY_DEFAULT = 0x607870
KEY_METHOD = 0x5906e8
GROUP_METHOD = 0x590760
KEY_GATE = 0x3cbefc
GROUP_GATE = 0x3cac14
VERIFY = 0x3cb934

# SEC 2 v2 section 2.8.1. OpenSSL stores six unsigned, big-endian fields.
P = 2**384 - 2**128 - 2**96 + 2**32 - 1
B = int("b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac"
        "656398d8a2ed19d2a85c8edd3ec2aef", 16)
GX = int("aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385"
         "502f25dbf55296c3a545e3872760ab7", 16)
GY = int("3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00"
         "a60b1ce1d7e819d7a431d7c90ea0e5f", 16)
N = int("ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0d"
        "b248b0a77aecec196accc52973", 16)


def selected(artifact):
    data = artifact.read_bytes()
    profiles = json.loads((ROOT / "experiments/arm64-client/profiles.json").read_text())["builds"]
    [profile] = [p["elf"] for p in profiles if p["source_revision"] == REV]
    must(hashlib.sha256(data).hexdigest() == CLIENT == profile["sha256"], "wrong production client")
    symbols, _ = integration.native.elf.machine.symbols(data)
    names = {
        "nitro": profile["functions"]["nitro_verify_signature"]["symbol"],
        "rust_verify": profile["functions"]["openssl_verify"]["symbol"],
        "openssl_init": "_RNvNtCs5K4bC0KDNye_11openssl_sys7openssl4init",
        "rust_curve": "_RNvMs0_NtCsckiUE2L5j3S_7openssl2ecNtB5_7EcGroup15from_curve_name",
        "rust_key": "_RNvMsb_NtCsckiUE2L5j3S_7openssl2ecINtB5_5EcKeyNtNtB7_4pkey6PublicE15from_public_key",
    }
    names.update((n, n) for n in (
        "EC_GROUP_new_by_curve_name", "EC_GROUP_new_by_curve_name_ex", "EC_GROUP_new_curve_GFp",
        "EC_GFp_mont_method", "ossl_ec_group_new_ex", "EC_GROUP_dup", "EC_KEY_new",
        "ossl_ec_key_new_method_int", "EC_KEY_set_group", "EC_KEY_set_public_key",
        "ECDSA_do_verify", "ossl_ecdsa_verify_sig", "ossl_ecdsa_simple_verify_sig", "__libc_start_main"))
    images = {}
    for local, name in names.items():
        [record] = [s for s in symbols if s["symbol"] == name]
        pc = record["address"]
        images[local] = (pc, integration.native.elf._linked_data(data, pc, record["size"], 5))
    return data, names, images


def relro(data, addr, size):
    return integration.native.elf._linked_data(data, addr, size, 6, relro=True)


def static_bindings(data, img):
    # Rust's group wrapper preserves W0 in W20 across OpenSSL initialization.
    words(img["nitro"], 0x38f43c, "52805960")
    bl(img["nitro"], 0x38f440, img["rust_curve"][0])
    words(img["rust_curve"], 0x3913c4, "2a0003f4 aa0803f3")
    bl(img["rust_curve"], 0x3913cc, img["openssl_init"][0])
    words(img["rust_curve"], 0x3913d0, "2a1403e0")
    bl(img["rust_curve"], 0x3913d4, img["EC_GROUP_new_by_curve_name"][0])
    words(img["EC_GROUP_new_by_curve_name"], 0x3c0a68, "2a0003e2 aa1f03e0 aa1f03e1 17fffea7")

    # Decode the initial entry address, then execute the exact bounded linear search
    # for the application's NID. X8 points eight bytes past each entry's NID.
    curve = img["EC_GROUP_new_by_curve_name_ex"]
    must(curve[0] == 0x3c0510, "unexpected curve entry")
    words(curve, 0x3c0530, "2a0203f3 7100045f 5400246b")
    first = adr(curve, 0x3c053c, 8, page=True)
    words(curve, 0x3c0540, "912bc108 52800a49 b85f810a 6b13015f 540000a0 f1000529 91008108 54ffff61 14000119 a9406d14")
    first += (word(curve, 0x3c0540) >> 10) & 4095
    count = (word(curve, 0x3c0544) >> 5) & 65535
    stride = (word(curve, 0x3c0558) >> 10) & 4095
    must((first - 8, count, stride) == (CURVE_LIST, 82, 32), "wrong curve list geometry")
    rows = list(struct.iter_unpack("<I4x3Q", relro(data, first - 8, count * stride)))
    index = next((i for i, row in enumerate(rows) if row[0] == NID), None)
    must(index == 11 and rows[index][1:3] == (PARAMS, 0), "wrong secp384r1 parameter or method row")
    packed = integration.native.elf._linked_data(data, PARAMS, 324, 4)
    must(struct.unpack_from("<4I", packed) == (406, 20, 48, 1), "unexpected field type/seed/width/cofactor")
    must(packed[36:] == b"".join(v.to_bytes(48, "big") for v in (P, P-3, B, GX, GY, N)),
         "linked P-384 domain parameters differ from SEC 2")

    # A null custom method chooses the generic field-specific constructor. The
    # loaded header's prime-field ID (406) selects GFp after successful BN reads.
    words(curve, 0x3c0590, "6940de95 9100429a b81ec3a9 b400051b")
    words(curve, 0x3c063c, "aa1f03f8 1400000f")
    words(curve, 0x3c06cc, "b4000578")
    words(curve, 0x3c0778, "b9400288 aa1603e0 7106591f 540001a1 f94013e1 f94007e2 aa1c03e3")

    # Native allocation and attachment sites for the ordinary constructors.
    for name, pc, target in (
        ("nitro", 0x38f624, "rust_key"), ("rust_key", 0x3917f4, "EC_KEY_new"),
        ("rust_key", 0x391804, "EC_KEY_set_group"), ("rust_key", 0x39181c, "EC_KEY_set_public_key"),
        ("EC_KEY_set_group", 0x3c5884, "EC_GROUP_dup"), ("EC_GROUP_dup", 0x3c6880, "ossl_ec_group_new_ex"),
        ("EC_GROUP_new_by_curve_name_ex", 0x3c0794, "EC_GROUP_new_curve_GFp"),
        ("EC_GROUP_new_curve_GFp", 0x3c0e04, "EC_GFp_mont_method"),
        ("EC_GROUP_new_curve_GFp", 0x3c0e1c, "ossl_ec_group_new_ex"),
        ("nitro", 0x38f768, "rust_verify"), ("rust_verify", 0x38f13c, "ECDSA_do_verify"),
    ):
        bl(img[name], pc, img[target][0])
    words(img["rust_verify"], 0x38f128, "aa0103e8 aa0003f3 aa0203e0 52800601 aa0803e2")
    words(img["EC_KEY_new"], 0x3c4c8c, "aa1f03e0 aa1f03e1 aa1f03e2 14000491")
    key = img["ossl_ec_key_new_method_int"]
    must(adr(key, 0x3c5f40, 8, page=True) + 2160 == KEY_DEFAULT, "wrong default EC key method address")
    words(key, 0x3c5f4c, "f9443908 52800100 aa1303e1 b9001276 f9000268")
    default, = struct.unpack("<Q", integration.native.elf._linked_data(data, KEY_DEFAULT, 8, 6))
    must(default == KEY_METHOD, "unexpected initial writable default EC key method")
    mont = img["EC_GFp_mont_method"]
    words(mont, 0x3cc5cc, "911d8000 d65f03c0")
    must(adr(mont, 0x3cc5c8, 0, page=True) + 1888 == GROUP_METHOD, "wrong group method")
    words(img["ossl_ec_group_new_ex"], 0x3c6120, "aa0203f3")
    words(img["ossl_ec_group_new_ex"], 0x3c617c, "f9000013")
    words(img["EC_GROUP_dup"], 0x3c687c, "f9400262")
    words(img["EC_KEY_set_group"], 0x3c5888, "f9000e60")
    must((img["ECDSA_do_verify"][0], img["ossl_ecdsa_verify_sig"][0],
          img["ossl_ecdsa_simple_verify_sig"][0]) == (KEY_GATE, GROUP_GATE, VERIFY), "wrong dispatch symbols")
    key_target, = struct.unpack("<Q", relro(data, KEY_METHOD + 112, 8))
    group_target, = struct.unpack("<Q", relro(data, GROUP_METHOD + 392, 8))
    must((key_target, group_target) == (GROUP_GATE, VERIFY), "wrong linked verify callbacks")
    return index


def steps(image, error_pc, inputs=None):
    """Decode the entire success path and the null branch, without changing memory."""
    registers = list(inputs) if inputs is not None else [f"x{i}" for i in range(31)]
    pc = image[0]
    while pc < error_pc:
        op = word(image, pc)
        dst, src = op & 31, (op >> 5) & 31
        if op & 0xffc00000 == 0xf9400000 and max(dst, src) < 31:  # LDR Xt,[Xn,#imm]
            registers[dst] = load(registers[src], 8 * ((op >> 10) & 4095))
        elif op & 0xff000000 == 0xb4000000 and dst < 31:          # CBZ Xt,err
            if branch(pc, op, 19, 5) != error_pc or pc + 8 != error_pc:
                raise ValueError("unexpected null-branch cut")
            condition = f"(= {registers[dst]} {bv(0)})"
            target_op = word(image, pc + 4)
            reg = (target_op >> 5) & 31
            if target_op & 0xfffffc1f != 0xd61f0000 or reg == 31: # BR Xn
                raise ValueError("expected an indirect tail branch")
            return condition, registers[reg], registers
        else:
            raise ValueError(f"unknown dispatch instruction at {pc:#x}")
        pc += 4
    raise ValueError("missing dispatch branch")


def load(base, offset=0):
    return f"(mem (bvadd {base} {bv(offset)}))"


def prove(solver, img, expected="unsat"):
    # An arbitrary 64-bit read function includes every valid aligned machine
    # memory. SP, flags, memory and all unmentioned registers are frame-preserved
    # by the decoded load/CBZ/BR sequence.
    decls = "(set-logic QF_UFBV)\n(declare-fun mem ((_ BitVec 64)) (_ BitVec 64))\n"
    decls += "".join(f"(declare-const x{i} (_ BitVec 64))\n" for i in range(31))
    key = steps(img["ECDSA_do_verify"], KEY_GATE + 16)
    group = steps(img["ossl_ecdsa_verify_sig"], GROUP_GATE + 20)
    key_method = load("x3")
    group_method = load(load("x3", 24))
    queries = []
    for (null, actual, regs), wanted in ((key, load(key_method, 112)), (group, load(group_method, 392))):
        preserved = " ".join(f"(= {regs[i]} x{i})" for i in range(31) if i not in (4,8))
        queries.append(f"(and (= {actual} {wanted}) (= {null} (= {wanted} {bv(0)})) {preserved})")
    # Execute the second entry with the registers actually left by the first.
    joined = steps(img["ossl_ecdsa_verify_sig"], GROUP_GATE + 20, key[2])
    frame = " ".join(f"(= {joined[2][i]} x{i})" for i in range(31) if i not in (4, 8))
    conditions = (f"(= {key_method} {bv(KEY_METHOD)}) (= {group_method} {bv(GROUP_METHOD)}) "
                  f"(= {load(bv(KEY_METHOD),112)} {bv(GROUP_GATE)}) "
                  f"(= {load(bv(GROUP_METHOD),392)} {bv(VERIFY)})")
    if expected == "unsat":
        witness = subprocess.run([solver, "-in"], input=decls + f"(assert (and {conditions}))\n(check-sat)\n",
                                 text=True, capture_output=True, check=True, timeout=20)
        must(witness.stdout.strip() == "sat", "inconsistent default-object premises")
    queries.append(f"(=> (and {conditions}) (and (not {key[0]}) (= {key[1]} {bv(GROUP_GATE)}) "
                   f"(not {joined[0]}) (= {joined[1]} {bv(VERIFY)}) {frame}))")
    outcomes = []
    for q in queries:
        run = subprocess.run([solver, "-in"], input=decls + f"(assert (not {q}))\n(check-sat)\n",
                             text=True, capture_output=True, check=True, timeout=20)
        outcomes.append(run.stdout.strip())
    if expected == "unsat" and outcomes != ["unsat"] * len(queries):
        raise ValueError(f"dispatch proof failed: {outcomes}")
    if expected == "sat" and ("sat" not in outcomes or set(outcomes) - {"sat","unsat"}):
        raise ValueError(f"mutated transfer rule admitted no counterexample: {outcomes}")
    return outcomes


def controls(data, img, solver):
    # Mutate only in memory, after authenticating and extracting the genuine image.
    for name, off, delta in (("ECDSA_do_verify",4,1024), ("ossl_ecdsa_verify_sig",8,1024),
                             ("ossl_ecdsa_verify_sig",0,1024), ("ECDSA_do_verify",12,32)):
        pc, original = img[name]
        altered = bytearray(original)
        struct.pack_into("<I",altered,off, struct.unpack_from("<I",altered,off)[0] + delta)
        prove(solver, {**img, name:(pc,altered)}, "sat")
    # Preserve the intended callback but assign it to X30. The BR now destroys
    # the caller's return address, which must fail the frame assertion.
    pc, original = img["ECDSA_do_verify"]
    damaged_lr = bytearray(original)
    for offset, mask, dest in ((4, 31, 30), (8, 31, 30), (12, 31 << 5, 30 << 5)):
        op, = struct.unpack_from("<I", damaged_lr, offset)
        struct.pack_into("<I", damaged_lr, offset, (op & ~mask) | dest)
    prove(solver, {**img, "ECDSA_do_verify": (pc, damaged_lr)}, "sat")
    for address, flags, wanted in (
        (CURVE_LIST + 11*32, 6, "parameter or method row"),
        (CURVE_LIST + 11*32 + 16, 6, "parameter or method row"),
        (PARAMS + 36, 4, "domain parameters"), (KEY_DEFAULT, 6, "writable default"),
        (KEY_METHOD + 112, 6, "linked verify callbacks"), (GROUP_METHOD + 392, 6, "linked verify callbacks"),
    ):
        # Change exactly the selected file-backed byte in a copy.
        phoff, = struct.unpack_from("<Q", data, 32)
        stride, count = struct.unpack_from("<HH", data, 54)
        headers = [struct.unpack_from("<II6Q", data, phoff + i * stride) for i in range(count)]
        [off] = [file_pos + address - base for kind, perms, file_pos, base, _, size, _, _ in headers
                 if kind == 1 and perms == flags and base <= address < base + size]
        changed = bytearray(data)
        changed[off] ^= 1
        try:
            static_bindings(changed,img)
        except ValueError as error:
            if wanted not in str(error):
                raise
        else:
            raise ValueError("changed table or parameter accepted")
    pc, code = img["nitro"]
    altered = bytearray(code)
    # MOV W0,#714 in place of MOV W0,#715.
    struct.pack_into("<I", altered, 0x38f43c - pc, 0x52805940)
    try:
        static_bindings(data, {**img, "nitro": (pc, altered)})
    except ValueError as error:
        if "unexpected instruction at 0x38f43c" not in str(error):
            raise
    else:
        raise ValueError("changed Nitro NID accepted")
    return 12


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls",action="store_true")
    args=p.parse_args()
    data, _, images = selected(args.elf)
    index = static_bindings(data, images)
    print(f"curve row {index}, NID {NID}, both immutable dispatch slots verified")
    print("Z3", prove(args.solver,images))
    if args.controls:
        print(f"{controls(data,images,args.solver)} dispatch and table controls rejected")
