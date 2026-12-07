"""Original public BIGNUM and ES384 decisions on the selected curve."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

GUEST = ("EC_GROUP_new_by_curve_name", "EC_GROUP_get_curve", "EC_POINT_new", "EC_POINT_oct2point",
         "EC_KEY_new", "EC_KEY_set_group", "EC_KEY_set_public_key", "BN_CTX_new", "BN_new",
         "BN_bin2bn", "BN_bn2binpad", "BN_sqr", "BN_mod_sqr", "ECDSA_SIG_new", "ECDSA_SIG_set0",
         "ECDSA_do_verify", "ECDSA_SIG_free", "read", "write", "__libc_start_main")
HERE = Path(__file__).resolve().parent

def be48(x):
    return x.to_bytes(48, "big")

def run(args, root, entries, client, prime, order, curve_b, gx, gy, builder):
    square_inputs = {0, 1, 2, 3, prime-2, prime-1, order-1, order, order+1}
    # Both possible positive significant widths of the 2*w-word exact square.
    for i in range(1, 7):
        for v in (1 << (64*(i-1)), 1 << (64*i-32), (1 << (64*i))-1):
            if v < prime:
                square_inputs.add(v)
    widths = sorted({(x*x).bit_length()//64 + int((x*x).bit_length()%64 != 0) for x in square_inputs})
    if widths != list(range(13)):
        raise ValueError("missing a square output width in native fixture")
    inputs, expected = bytearray(), bytearray()
    for x in sorted(square_inputs):
        inputs.extend(bytes(1)+be48(x)+bytes(144))
        expected.extend((x*x).to_bytes(96, "big")+be48(x*x%prime))
    # Q=G and e+r=s gives K=G. With e+r=0 the correct sum is infinity.
    key = bytes([2 + gy%2])+be48(gx)
    cases = [("equal", key, 1, gx%order, (1+gx)%order, 1),
             ("different", key, 1, (gx+1)%order, (2+gx)%order, 0),
             ("infinity", key, order-1, 1, 1, -1)]
    # A finite point with x above n exercises the actual subtract-before-compare
    # path. e=0, s=r implies K=Q, independently of Q's discrete logarithm.
    x = order+1
    while x < prime:
        rhs = (x**3 - 3*x + curve_b) % prime
        y = pow(rhs, (prime+1)//4, prime)
        if y*y%prime == rhs:
            break
        x += 1
    if not order < x < prime or y*y%prime != rhs:
        raise ValueError("no public point between the order and field modulus")
    high = bytes([2+y%2])+be48(x)
    cases.extend([("high_x_equal", high, 0, x-order, x-order, 1),
                  ("high_x_different", high, 0, x-order+1, x-order+1, 0)])
    for _, public, e, r, s, status in cases:
        inputs.extend(public+be48(e)+be48(r)+be48(s))
        expected.extend(status.to_bytes(4, "little", signed=True))
    selected = {("libc_start" if n == "__libc_start_main" else n): entries[n] for n in GUEST}
    with tempfile.TemporaryDirectory(dir=args.work) as temp:
        work = Path(temp)
        asm = work/"probe.s"
        subprocess.run([args.clang, "-target", "aarch64-linux", "-ffreestanding", "-Os",
                        "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-S",
                        HERE/"public.c", "-o", asm], check=True)
        prefix = (root/"proof/client-p384/fixture.S").read_text().split("run_case:\n")
        if len(prefix) != 2:
            raise ValueError("unexpected probe entry")
        image = builder(args.elf, work, args.clang, args.lld, selected, prefix[0]+asm.read_text(), client)
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            child = subprocess.run([args.qemu, "-cpu", cpu, image], input=bytes(inputs),
                                   capture_output=True, check=True, timeout=90)
            if child.stderr or child.stdout != expected:
                raise ValueError("original public arithmetic/status observation differs for "+cpu)
            profiles[cpu] = hashlib.sha256(child.stdout).hexdigest()
    return dict(square_inputs=len(square_inputs), square_significant_widths=widths,
                callback_status={label: status for label, *_, status in cases}, high_x_minus_n=x-order,
                input_sha256=hashlib.sha256(inputs).hexdigest(), output_sha256=profiles)
