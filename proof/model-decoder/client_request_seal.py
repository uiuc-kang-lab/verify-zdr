"""The trusted client's public Seal adapter and relocated nonempty encryption cutpoints."""
import ast
import inspect
from types import FunctionType

from client_application_verdict import bytes_le
import client_response_stream as payload
from client_response_open import SET, VTABLE, STREAM, Transport, fixed
from transport_seal_state import seal_claims

SEAL, ENCRYPT, DETACHED = 0x5138C8, 0x5149B8, 0x51711C
AFTER_ENCRYPT, CALL_RETURN = 0x51393C, 0x3840B4
MIN_RECORD, MAX_RECORD = 9, 61449

# The service checker expresses its claims in physical AArch64 program
# counters. Instantiate only its constants; the decoded code remains the
# original instruction stream read from the client ELF.
SERVICE_ENCRYPT, SERVICE_DETACHED = 0xB42330, 0xB44A84
TARGETS = {0xB43D40: 0x5163D8, 0xB44CD4: STREAM, 0xB45184: 0x517B04,
           0xB451BC: 0x517B3C, 0xB452E8: 0x517C68, 0xB8D220: 0x56C2F0,
           0xB8D3B0: 0x56C480}


def client_pc(pc):
    if pc in TARGETS:
        return TARGETS[pc]
    if SERVICE_ENCRYPT <= pc < SERVICE_ENCRYPT + 1040:
        return ENCRYPT + pc - SERVICE_ENCRYPT
    if SERVICE_DETACHED <= pc < SERVICE_DETACHED + 592:
        return DETACHED + pc - SERVICE_DETACHED
    raise ValueError(f"unbound address in encryption proof: {pc:#x}")


def encrypt_claims(programs):
    source = inspect.getsource(seal_claims)
    old = 'domain = join(le(bv(10), "n"), le("n", bv(61450)), le("cap", bv(61466)))'
    if source.count(old) != 1:
        raise ValueError("changed service checker length domain")
    source = source.replace(old, 'domain = join(le(bv(9), "n"), le("n", bv(61449)), le("cap", bv(61465)))')
    class Link(ast.NodeTransformer):
        def visit_Constant(self, node):
            if type(node.value) is int and node.value >= 0x200000:
                return ast.copy_location(ast.Constant(client_pc(node.value)), node)
            return node
    tree = Link().visit(ast.parse(source))
    space = dict(seal_claims.__globals__)
    exec(compile(tree, "<checked client encryption cutpoints>", "exec"), space)
    return space["seal_claims"](programs)


class RequestPayload(payload.Payload):
    def length(self, low, high, witness):
        if (low, high) != (10, 61450):
            raise ValueError("unexpected inherited response range")
        return super().length(MIN_RECORD, MAX_RECORD, witness)


def payload_tail(image, residue):
    # This is the very same stream symbol. Widen the lower endpoint by one
    # byte and resume at the return of the encryption callsite.
    run = FunctionType(payload.tail.__code__, dict(payload.tail.__globals__, Payload=RequestPayload, RETURN=0x517250))
    return run(image, residue)


def one_time_key(image):
    s = payload.Payload(image, stack_bytes=400, sp_offset=400)
    s.count = 32
    core = s.place("counter_zero_stream", 129, True)
    s.tail = s.place("private_destination", 32, True)
    zero = list(b"expand 32-byte k") + s.arbitrary("T1_byte_", 32) + [0] * 16
    s.write(core, zero)
    s.write(core + s.bv(128), [0])
    s.write(s.tail, bytes(32))
    s.put(x0=core, x1=s.tail, x2=32, x30=0x514BC4)
    s.start(STREAM)
    s.until(payload.BULK)
    desc = s.word("sp") + s.bv(8)
    s.args("counter zero bulk state and descriptor", core, desc)
    s.bytes_at("empty in-place block-zero bulk descriptor", desc, bytes_le(s,s.tail,8)*2 + [0]*8)
    # Execute the actual zero-block bulk path before reaching the scalar leaf.
    s.until(payload.SCALAR)
    s.args("derive authenticator from scalar block zero", core, core + s.bv(64))
    s.bytes_at("counter zero and original T1 at scalar entry", core, zero)
    block = s.arbitrary("numerical_block_zero_", 64)
    s.ordinary("HOL ChaCha20 block at counter zero", 0x517524)
    s.write(core + s.bv(64), block)
    s.write(core + s.bv(48), [1,0,0,0])
    s.until(0x514BC4)
    s.bytes_at("exact first half of block zero becomes the one-time key", s.tail, block[:32])
    s.add("block-zero caller stack restored", s.word("sp"), s.sp)
    return s.result()


def public_adapter(image, success=True):
    s = Transport(image, stack_bytes=0xB00, sp_offset=0x500)
    n = s.length(MIN_RECORD, MAX_RECORD, 41)
    capacity = n + s.bv(16)
    i = s.symbol("arbitrary_plaintext_index", 2)
    s.domain.append(s.a.bvult(i, n))
    src = s.place("unchanged_request_record", MAX_RECORD)
    dst = s.place("outgoing_wire_body", MAX_RECORD + 16, True)
    obj = s.place("cipher_object", 32, True)
    key = s.arbitrary("original_send_key_", 32)
    tag = s.arbitrary("tag_over_ciphertext_", 16)
    byte = s.symbol("original_request_byte", 0x51, 8)
    mask = s.symbol("counter_one_keystream_byte", 0x92, 8)
    local = s.sp + s.bv(0x290)
    receiver = local + s.bv(128)
    s.write(local, key)
    s.words(receiver + s.bv(48), obj, VTABLE)
    for offset, target in ((32, SET), (40, ENCRYPT)):
        if int.from_bytes(fixed(s, VTABLE + offset, 8, 6), "little") != target:
            raise ValueError("changed cipher vtable")
    s.write(src + i, [byte])
    fp = s.sp + s.bv(0x3E0)
    ad = fp - s.bv(1)
    s.put(x24=src, x6=n, x22=capacity, x7=dst, x29=fp)
    s.start(0x38408C)
    s.until(SEAL)
    s.args("actual client request Seal ABI", receiver, local, 0, ad, 0, src, n, dst)
    s.bytes_at("request output capacity at entry", s.sp, bytes_le(s,capacity,8))
    s.add("request return link", s.word("x30"), CALL_RETURN)
    bank = {k:s.word(k) for k in ("sp", *(f"x{j}" for j in range(19,31)))}
    s.until(SET)
    s.args("install this request's T1", obj, local)
    s.until(ENCRYPT)
    s.args("original Snow encryption arguments", obj, 0, ad, 0, src, n, dst, capacity)
    s.bytes_at("installed T1", obj, key)
    s.bytes_at("input still contains its original record", src+i, [byte])
    # The independently checked Snow middle performs the sole initial copy,
    # in-place transform and complete tag store. A wrong count also exercises
    # the adapter's fail-closed assertion.
    s.ordinary("numerically refined Snow encrypt", AFTER_ENCRYPT)
    s.write(dst+i, [byte ^ mask])
    s.write(dst+n, tag)
    if success:
        count = capacity
    else:
        count = s.symbol("provider_wrong_count", 17)
        s.domain.append(s.a.distinct(count,capacity))
    s.put(x0=count)
    s.until(SET)
    s.args("retire original cipher object using zero key", obj, 0x22E340)
    s.until(CALL_RETURN, 0x513988)
    s.bytes_at("installed key retired", obj, bytes(32))
    s.bytes_at("provider key input unchanged", local, key)
    s.bytes_at("request record unchanged", src+i, [byte])
    s.bytes_at("in-place ciphertext survives retirement", dst+i, [byte ^ mask])
    s.bytes_at("complete tag survives retirement", dst+n, tag)
    if success:
        s.add("successful seal returns to request", s.word("pc"), CALL_RETURN)
        s.add("public seal returns exact combined length", s.word("x0"), capacity)
        for reg, val in bank.items():
            s.add("restored caller " + reg, s.word(reg), val)
        s.until(0x3840BC, 0x3841D0)
        s.add("caller accepts exact encrypted count", s.word("pc"), 0x3840BC)
    else:
        s.add("provider reported count rejected", s.word("pc"), 0x513988)
    return s.result()


def drop_stream(image):
    s = Transport(image, stack_bytes=240, sp_offset=128)
    core = s.place("stream_object", 129, True)
    original = s.arbitrary("initial_stream_byte_", 129)
    s.write(core,original)
    s.write_windows = [(core + s.bv(64), 65)]
    s.put(x0=core, x30=0x5172F8)
    saved = {k:s.word(k) for k in ("sp", *(f"x{i}" for i in range(19,31)))}
    s.start(0x5163D8)
    s.until(0x5172F8)
    s.bytes_at("dropped stream preserves first 64 bytes and clears its cache and cursor",
               core,original[:64]+[0]*65)
    for k,v in saved.items():
        s.add("stream drop preserves "+k,s.word(k),v)
    return s.result()
