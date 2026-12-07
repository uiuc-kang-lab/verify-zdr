"""Run the linked simple ECDSA verifier with symbolic OpenSSL callee contracts."""
from check_rng import adr, must, words
from transition import branch, signed, word
from scalars import ACCEPT, REJECT


def verify_path(images, *, failed=None, in_range=True, cmp_result=0):
    body = images["ossl_ecdsa_simple_verify_sig"]
    targets = {pc: name for name,(pc,_) in images.items()}
    pc = body[0]
    initial = [f"caller_x{i}" for i in range(31)]
    reg = initial.copy()
    reg[:4] = ["digest",48,0 if failed == "null_signature" else "sig",0 if failed == "null_key" else "key"]
    stack = {}
    sp = 0
    public = 0 if failed == "null_public" else "Q"
    bn = {"r":"r", "s":"s", "order":"n"}
    calls = []
    seen = set()
    compared = None
    ctx_gets = 0
    products = 0
    point = None
    flags = None
    fail_seen = failed in ("null_signature","null_key")

    def read(r):
        return 0 if r == 31 else reg[r]

    def load(base, off):
        if isinstance(base,int) and base+off in stack:
            return stack[base+off]
        return {("key",80): "libctx", ("sig",0):"r", ("sig",8):"s"}[base,off]

    def call(name):
        nonlocal ctx_gets, products, point, compared, fail_seen
        calls.append(name)
        args = reg[:6]
        # AAPCS calls may destroy all caller-saved registers and flags.
        reg[:19] = [None]*19
        reg[30] = None

        def has_failed(label):
            nonlocal fail_seen
            if failed == label:
                fail_seen = True
                return True
            return False

        if name in ("ERR_new","ERR_set_debug","ERR_set_error"):
            return None
        if name == "EC_KEY_get0_group":
            must(args[0] == "key","bad key getter")
            return 0 if has_failed("null_group") else "group"
        if name == "EC_KEY_get0_public_key":
            must(args[0] == "key","bad point getter")
            has_failed("null_public")
            return public
        if name == "EC_KEY_can_sign":
            must(args[0] == "key","bad capability query")
            return int(not has_failed("cannot_sign"))
        if name == "BN_CTX_new_ex":
            must(args[0] == "libctx","bad library context")
            return 0 if has_failed(name) else "ctx"
        if name in ("BN_CTX_start","BN_CTX_end","BN_CTX_free"):
            must(args[0] == "ctx","incorrect context lifecycle")
            return None
        if name == "BN_CTX_get":
            must(args[0] == "ctx","incorrect context allocation")
            slot = ("u1","u2","m","X")[ctx_gets]
            ctx_gets += 1
            # BN_CTX_get propagates a failed allocation to subsequent gets.
            bad = failed and failed.startswith("scratch_") and ctx_gets >= int(failed[-1])
            if bad:
                fail_seen = True
            return 0 if bad else slot
        if name == "EC_GROUP_get0_order":
            must(args[0] == "group","wrong order source")
            return 0 if has_failed("null_order") else "order"
        if name == "ossl_ec_group_do_inverse_ord":
            group,dst,src,ctx = args[:4]
            must((group,ctx) == ("group","ctx"),"wrong inversion context")
            bn[dst] = ("inv",bn[src],"n")
            return int(not has_failed(name))
        if name == "BN_num_bits":
            must(args[0] == "order","measured wrong group order")
            return 384
        if name == "BN_bin2bn":
            source, size, dst = args[:3]
            must((source,size) == ("digest",48),"wrong digest operand or truncation")
            bn[dst] = ("be48",source)
            return 0 if has_failed(name) else dst
        if name == "BN_mod_mul":
            dst,left,right,mod,ctx = args[:5]
            must(ctx == "ctx","wrong product context")
            products += 1
            bn[dst] = ("mulmod",bn[left],bn[right],bn[mod])
            return int(not has_failed("product_"+str(products)))
        if name == "EC_POINT_new":
            must(args[0] == "group","wrong point allocation group")
            return 0 if has_failed(name) else "point"
        if name == "EC_POINT_mul":
            group,dst,g_scalar,q,q_scalar,ctx = args
            must((group,dst,ctx) == ("group","point","ctx"),"wrong point multiply target")
            point = ("add",("mul",bn[g_scalar],"G"),("mul",bn[q_scalar],q))
            return int(not has_failed(name))
        if name == "EC_POINT_get_affine_coordinates":
            group,src,x,y,ctx = args[:5]
            must((group,src,y,ctx) == ("group","point",0,"ctx"),"wrong affine conversion")
            bn[x] = ("affine_x",point)
            return int(not has_failed(name))
        if name == "BN_nnmod":
            dst,x,mod,ctx = args[:4]
            must(ctx == "ctx","wrong final reduction context")
            bn[dst] = ("mod",bn[x],bn[mod])
            return int(not has_failed(name))
        if name == "BN_ucmp":
            compared = (bn[args[0]],bn[args[1]])
            return cmp_result & 0xffffffff
        if name == "EC_POINT_free":
            must(args[0] in (0,"point"),"wrong point free")
            return None
        raise ValueError("unexpected verifier call: "+name)

    while pc not in seen:
        seen.add(pc)
        if pc == 0x3cb9f0:
            # scalars.range_query has proved this complete native fragment. The
            # inlined pure BN callees use only volatile registers and no stores.
            must((reg[20], reg[25]) == ("sig", "order"), "wrong scalar gate inputs")
            reg[:19] = [None]*19
            reg[30] = None
            flags = None
            pc = ACCEPT if in_range else REJECT
            continue
        op = word(body,pc)
        d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
        next_pc = pc+4
        if op >> 26 == 0x25:                         # BL
            target = branch(pc,op,26,0)
            reg[0] = call(targets[target])
            flags = None
        elif op >> 26 == 5:                          # B
            next_pc = branch(pc,op,26,0)
        elif op & 0x7e000000 == 0x34000000:        # CBZ/CBNZ Wt or Xt
            value = read(d)
            if value is None:
                raise ValueError("branch reads uninitialized register")
            if (value != 0) == bool(op & (1<<24)):
                next_pc = branch(pc,op,19,5)
        elif op & 0xff000010 == 0x54000000:        # B.GE on signed W comparison
            must((op & 15) == 10 and flags is not None, "unmodeled branch condition")
            if flags[0] >= flags[1]:
                next_pc = branch(pc,op,19,5)
        elif op & 0xffe0ffe0 in (0xaa0003e0,0x2a0003e0): # MOV Xd,Xm or Wd,Wm
            reg[d] = read(m)
            if op >> 31 == 0:
                reg[d] &= 0xffffffff
        elif op & 0xff800000 in (0x52800000,0x12800000,0x72800000): # MOVZ/MOVN/MOVK Wd
            value = (op >> 5) & 65535
            shift = 16 * ((op >> 21) & 1)
            kind = op & 0xff800000
            reg[d] = (value << shift if kind == 0x52800000 else
                      ~(value << shift) if kind == 0x12800000 else
                      (read(d) & ~(65535 << shift)) | value << shift) & 0xffffffff
        elif op & 0x9f000000 == 0x90000000:         # ADRP
            reg[d] = adr(body,pc,d,page=True)
        elif op & 0xffc00000 in (0x91000000,0xd1000000,0x11000000):  # ADD/SUB immediate
            imm = (op >> 10) & 4095
            value = (sp if n==31 else read(n)) + (-imm if op>>30==3 else imm)
            if d == 31:
                sp = value
            else:
                reg[d] = value
        elif op & 0xffc00000 in (0xa9000000,0xa9400000): # STP/LDP Xt,Xt2,[SP,#off]
            must(n==31,"unsupported register-pair base")
            address = sp + 8*signed((op >> 15) & 127,7)
            t2 = (op >> 10) & 31
            if op & (1<<22):
                reg[d],reg[t2] = stack[address],stack[address+8]
            else:
                stack[address],stack[address+8] = read(d),read(t2)
        elif op & 0xbfc00000 in (0xb9000000,0xb9400000): # LDR/STR W/X unsigned offset
            width = 8 if op & (1<<30) else 4
            off = width*((op >> 10)&4095)
            base = sp if n==31 else read(n)
            if op & (1<<22):
                reg[d] = load(base,off)
            else:
                must(n==31,"unexpected callback store outside stack")
                stack[sp+off] = read(d)
        elif op & 0xffe0801f == 0x6b00001f:          # CMP Wn,Wm,LSL #shift
            flags = (signed(read(n),32), signed((read(m)<<((op>>10)&31)) & 0xffffffff,32))
        elif op & 0xffc0001f == 0x7100001f:          # CMP Wn,#imm
            flags = (signed(read(n),32), (op >> 10)&4095)
        elif op & 0xffffffe0 in (0x1a9f17e0,0x1a9f07e0):  # CSET Wd,EQ/NE
            reg[d] = int((flags[0] == flags[1]) == bool(op & (1<<12)))
        elif op == 0xd65f03c0:                       # RET X30
            must(sp==0 and reg[19:]==initial[19:], "original stack or callee-saved register lost")
            must(failed is None or fail_seen, "requested helper failure was never reached")
            return signed(reg[0],32), calls, compared
        else:
            raise ValueError(f"unmodeled callback instruction at {pc:#x}: {op:#x}")
        pc = next_pc
    raise ValueError("unexpected verifier loop")


def equation(images):
    words(images["EC_KEY_get0_group"],0x3c5840,"f9400c00 d65f03c0")
    words(images["EC_KEY_get0_public_key"],0x3c59fc,"f9401000 d65f03c0")
    words(images["EC_KEY_can_sign"],0x3c5ea0,
          "f9400c08 b40000e8 f9400108 b40000a8 b9400108 52800029 0a680920 d65f03c0 2a1f03e0 d65f03c0")
    # All admitted failures precede the ordinary final comparison.
    failed_calls = ("null_signature","null_key","null_group","null_public","cannot_sign","BN_CTX_new_ex",
                    "scratch_1","scratch_2","scratch_3","scratch_4","null_order",
                    "ossl_ec_group_do_inverse_ord","BN_bin2bn","product_1","product_2",
                    "EC_POINT_new","EC_POINT_mul","EC_POINT_get_affine_coordinates","BN_nnmod")
    for failed in failed_calls:
        status, calls, compared = verify_path(images,failed=failed)
        must(status == -1 and compared is None and "ERR_set_error" in calls, "wrong operational error return")
    status, calls, compared = verify_path(images,in_range=False)
    must(status==0 and compared is None and "ERR_set_error" in calls and
         "ossl_ec_group_do_inverse_ord" not in calls and
         calls[-3:] == ["BN_CTX_end","BN_CTX_free","EC_POINT_free"], "bad scalar reached arithmetic or wrong return")
    inverse = ("inv","s","n")
    u1 = ("mulmod",("be48","digest"),inverse,"n")
    u2 = ("mulmod","r",inverse,"n")
    wanted = ("mod",("affine_x",("add",("mul",u1,"G"),("mul",u2,"Q"))),"n")
    # A normalized 0..6-limb BN_ucmp returns a top difference in [-6,6]
    # or the first unequal limb's +/-1. Include every possible encoding.
    for cmp_result in range(-6,7):
        status, calls, compared = verify_path(images,cmp_result=cmp_result)
        must(compared == (wanted,"r"), "linked arguments compute a different ECDSA equation")
        must(status == int(cmp_result == 0), "incorrect final comparison return")
    return len(failed_calls)+14
