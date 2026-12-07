#!/usr/bin/env python3
"""Check the linked BIGNUM comparator and P-384 signature scalar branches."""
import subprocess

from dispatch import N
from check_rng import bl, integration, must, words
from transition import branch, bv, word

SMALL = 0x3a6fec
REJECT = 0x3cba40
ACCEPT = 0x3cbba4


def routines(data):
    symbols, _ = integration.native.elf.machine.symbols(data)
    names = ("BN_is_zero", "BN_is_negative", "BN_ucmp", "EC_GROUP_get0_order",
             "ossl_ecdsa_simple_verify_sig", "ossl_ec_group_do_inverse_ord",
             "EC_KEY_get0_group", "EC_KEY_get0_public_key", "EC_KEY_can_sign",
             "BN_CTX_new_ex", "BN_CTX_start", "BN_CTX_get",
             "ERR_new", "ERR_set_debug", "ERR_set_error", "BN_CTX_end", "BN_CTX_free", "EC_POINT_free",
             "BN_num_bits", "BN_bin2bn", "BN_rshift", "BN_mod_mul", "EC_POINT_new",
             "EC_POINT_mul", "EC_POINT_get_affine_coordinates", "BN_nnmod")
    out = {}
    for name in names:
        [record] = [s for s in symbols if s["symbol"] == name]
        pc, size = record["address"], record["size"]
        out[name] = (pc, integration.native.elf._linked_data(data, pc, size, 5))
    return out


def dec(name, width):
    return f"(declare-const {name} (_ BitVec {width}))\n"


def check(solver, decls, goal, expected="unsat"):
    query = "(set-logic QF_BV)\n" + decls + f"\n(assert (not {goal}))\n(check-sat)\n"
    result = subprocess.run([solver, "-in"], input=query, text=True, capture_output=True,
                            check=True, timeout=45).stdout.strip()
    if result != expected:
        raise ValueError(f"expected {expected} for native scalar query, found {result}")


def lo(x):
    return f"((_ extract 31 0) {x})"


def up(x):
    return f"((_ zero_extend 32) {x})"


def ite(condition, yes, no):
    return f"(ite {condition} {yes} {no})"


def cmpword(a, b, previous):
    return ite(f"(= {a} {b})", previous, ite(f"(bvult {a} {b})", bv(-1,32), bv(1,32)))


def limb_update(image):
    """Decode one branchless comparator iteration (its 64- and 32-bit ALU words)."""
    regs = {0: up("previous"), 11: "a", 12: "b", 31: bv(0)}
    defs = []
    for pc in range(0x3a7024, 0x3a706c, 4):
        op = word(image,pc)
        dst, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
        key = op & 0xffe0fc00
        a = regs[n]
        if key in (0xcb000000,0xca000000,0xaa000000):   # SUB/EOR/ORR Xd,Xn,Xm
            name = {0xcb000000:"bvsub",0xca000000:"bvxor",0xaa000000:"bvor"}[key]
            value = f"({name} {a} {regs[m]})"
        elif op & 0xfffffc00 == 0x937ffc00:             # ASR Xd,Xn,#63
            value = f"(bvashr {a} {bv(63)})"
        elif key in (0x0a000000,0x2a000000):             # AND/ORR Wd,Wn,Wm
            name = "bvand" if key == 0x0a000000 else "bvor"
            value = up(f"({name} {lo(a)} {lo(regs[m])})")
        elif key == 0x2a200000 and n == 31:              # MVN Wd,Wm
            value = up(f"(bvnot {lo(regs[m])})")
        elif op & 0xfffffc00 == 0x12000000:             # AND Wd,Wn,#1
            value = up(f"(bvand {lo(a)} {bv(1,32)})")
        else:
            raise ValueError(f"unknown limb arithmetic at {pc:#x}")
        var = f"u{pc:x}"
        defs.append(f"(define-fun {var} () (_ BitVec 64) {value})\n")
        regs[dst] = var
    return "".join(defs), lo(regs[0])


def comparison(solver, images, expected_update="unsat"):
    image = images["BN_ucmp"]
    must(image[0] == SMALL, "wrong BN_ucmp entry")
    words(image, SMALL, "f9400009 3940500c f940002a b9400808 b940082b 361003ac "
                        "6b0b011f 54000361 7100051f 5400050b 2a1f03e0 "
                        "f840852b f1000508 f840854c")
    words(image, 0x3a706c, "54fffd61 14000003 6b0b0100 54000040 d65f03c0 "
                           "d100214a d1002129 7100051f 5400012b f868792b f868794c "
                           "d1000508 eb0c017f 54ffff40 52800028 5a888500 d65f03c0 2a1f03e0 d65f03c0")
    decls = dec("a",64) + dec("b",64) + dec("previous",32)
    program, result = limb_update(image)
    check(solver, decls + program, f"(= {result} {cmpword('a','b','previous')})", expected_update)
    if expected_update != "unsat":
        return 1
    # Ordinary unequal-limb exit: CMP Xa,Xb; CNEG W0,W8,LS with W8=1.
    # LS is unsigned <=. Equal limbs branch to the next lower index instead.
    ordinary = ite("(bvule a b)", bv(-1,32), bv(1,32))
    check(solver, decls, f"(=> (distinct a b) (= {ordinary} {cmpword('a','b','previous')}))")

    # The actual loop cursors above are +8 from the least significant word
    # for the branchless path, and base-8 + 8*remaining for the early-exit path.
    # Instantiate the verified update for all equal top counts through 384 bits.
    for top in range(1,7):
        decls = "".join(dec(f"{p}{i}",64) for i in range(top) for p in ("a","b"))
        ct = bv(0,32)
        for i in range(top):
            a,b = f"a{i}", f"b{i}"
            ct = cmpword(a,b,ct)
        # At the most significant mismatch the ordinary loop returns immediately.
        def scan(i):
            if i < 0:
                return bv(0,32)
            a,b = f"a{i}",f"b{i}"
            return ite(f"(= {a} {b})",scan(i-1),ite(f"(bvule {a} {b})",bv(-1,32),bv(1,32)))
        early = scan(top-1)
        def magnitude(prefix):
            v = prefix + "0"
            for i in range(1,top):
                v = f"(concat {prefix}{i} {v})"
            return v
        want = cmpword(magnitude("a"),magnitude("b"),bv(0,32))
        check(solver, decls, f"(and (= {ct} {want}) (= {early} {want}))")
    # Unequal tops return the 32-bit subtraction directly, on both flag paths.
    # Normalize leading zero limbs exactly as a canonical OpenSSL BIGNUM does.
    topa, topb = top_expr("A"), top_expr("B")
    retval = f"(bvsub {topa} {topb})"
    goal = f"(=> (distinct {topa} {topb}) (and (= (bvslt {retval} {bv(0,32)}) (bvult A B)) (distinct {retval} {bv(0,32)})))"
    check(solver, dec("A",384)+dec("B",384), goal)
    return 9


def top_expr(x):
    top = bv(0,32)
    for i in range(6):
        limb = f"((_ extract {64*i+63} {64*i}) {x})"
        top = ite(f"(= {limb} {bv(0)})",top,bv(i+1,32))
    return top


def range_query(solver, images, expected="unsat"):
    body = images["ossl_ecdsa_simple_verify_sig"]
    for name, encoding in (
        ("BN_is_zero","b9400808 7100011f 1a9f17e0 d65f03c0"),
        ("BN_is_negative","b9401008 7100011f 1a9f07e0 d65f03c0"),
        ("EC_GROUP_get0_order","f9400800 d65f03c0"),
    ):
        words(images[name], images[name][0], encoding)
    words(body, 0x3cb9e0, "aa1503e0")
    bl(body, 0x3cb9e4, images["EC_GROUP_get0_order"][0])
    words(body, 0x3cb9e8, "b4000b00 aa0003f9")
    # X20 is the ECDSA_SIG, X25 the order returned from group+16. Verify all
    # actual operand loads and BL targets, then interpret the conditional exits.
    def gate(pc, x0=None, x1=None, w0=None):
        if pc == ACCEPT:
            return "true"
        if pc == REJECT:
            return "false"
        op = word(body,pc)
        if op in (0xf9400280,0xf9400680):
            return gate(pc+4, "r" if op==0xf9400280 else "s",x1,w0)
        if op == 0xaa1903e1:
            return gate(pc+4,x0,"order",w0)
        if op >> 26 == 0x25:
            target = branch(pc,op,26,0)
            must(x0 in ("r","s"),"unexpected BIGNUM argument")
            if target == images["BN_is_zero"][0]:
                out = ite(f"(= {top_expr(x0)} {bv(0,32)})",bv(1,32),bv(0,32))
            elif target == images["BN_is_negative"][0]:
                out = ite(f"(distinct {x0}neg {bv(0,32)})",bv(1,32),bv(0,32))
            elif target == images["BN_ucmp"][0] and x1=="order":
                # The comparator proof supplies its sign and zero. Only bit 31
                # is observed here, so its particular nonzero encoding is immaterial.
                out = cmpword(x0,bv(N,384),bv(0,32))
            else:
                raise ValueError(f"unknown scalar callee at {pc:#x}")
            return gate(pc+4,None,None,out)
        if op & 31 == 0 and op & 0xff000000 == 0x35000000:  # CBNZ W0
            cond = f"(distinct {w0} {bv(0,32)})"
            dest = branch(pc,op,19,5)
        elif op & 31 == 0 and op & 0xfef80000 == 0x36f80000: # TB[ N ]Z W0,#31
            cond = f"(= ((_ extract 31 31) {w0}) #b{1 if op & (1<<24) else 0})"
            dest = branch(pc,op,14,5)
        else:
            raise ValueError(f"unknown scalar guard instruction at {pc:#x}")
        return ite(cond,gate(dest,x0,x1,w0),gate(pc+4,x0,x1,w0))
    decls = "".join(dec(k,384)+dec(k+"neg",32) for k in ("r","s"))
    want = " ".join(f"(and (= {k}neg {bv(0,32)}) (bvugt {k} {bv(0,384)}) (bvult {k} {bv(N,384)}))" for k in ("r","s"))
    check(solver,decls,f"(= {gate(0x3cb9f0)} (and {want}))",expected)
    words(body,ACCEPT,"f9400682 aa1503e0 aa1a03e1 aa1303e3")
    bl(body,ACCEPT+16,images["ossl_ec_group_do_inverse_ord"][0])
    return 1
