"""Carry one constructor's provider, private input and binding into the worker's receive key."""

import hashlib
import struct
from dataclasses import dataclass
from operator import add, and_, eq, ge, gt, le, lt, ne, rshift, sub

from check_finished_channel import (
    CIPHER_TABLE,
    DEALLOCATE,
    NSM_FILL,
    READ,
    RNG_TABLE,
    SPLIT,
    WRITE,
    labels,
)
from finish_byte_machine import A, FinishMachine, Opaque, octets
from kv_lifetime_machine import MASK, plus, register, require

NAME = b"Noise_NK_25519_ChaChaPoly_SHA256"
PUBLIC, HASH, DIGEST = 0xB0ED6C, 0xB0EC5C, 0xB07E10
CONSTRUCTOR, EVIDENCE = 0xB080E0, 0xB139A4
ENCODE, WRITE_ALL, FRAME = 0xB4C2DC, 0xB0C328, 0xB06440
MEMCPY, CIPHER_SET, DECRYPT = 0xB8D220, 0xB41E90, 0xB41EAC


# Free byte functions distinguish outputs until their operands match. DH
# commutativity is used only for two honestly generated public keys, as in
# the accepted DALEK_HONEST_SHARED theorem.
def public(scalar):
    return ("rfcx25519", scalar, 9)


def shared(local, peer):
    return ("honest-DH", *sorted((local, peer)))


def flight(ck, h, local, peer, sender):
    public_bytes = public(sender)
    mixed = ("SHA256", h, public_bytes)
    prk = ("HMAC", ck, shared(local, peer))
    next_ck = ("HMAC", prk, 1)
    handshake_key = ("HMAC", prk, next_ck, 2)
    tag = ("ChaChaPoly-empty", handshake_key, 0, mixed)
    return next_ck, ("SHA256", mixed, tag), labels(public_bytes, 32) + labels(tag, 16)


def schedule():
    initial = ("SHA256", ("SHA256", NAME, "offer binding"), public("responder static"))
    r1 = flight(
        NAME, initial, "responder static", "client ephemeral", "client ephemeral"
    )
    c1 = flight(
        NAME, initial, "client ephemeral", "responder static", "client ephemeral"
    )
    require(r1 == c1, "honest first-flight value disagreement")
    r2 = flight(
        r1[0], r1[1], "responder ephemeral", "client ephemeral", "responder ephemeral"
    )
    c2 = flight(
        c1[0], c1[1], "client ephemeral", "responder ephemeral", "responder ephemeral"
    )
    require(r2 == c2, "honest second-flight value disagreement")
    prk = ("HMAC", r2[0], b"")
    first = ("HMAC", prk, 1)
    return r1, r2, labels(first, 32), labels(("HMAC", prk, first, 2), 32), initial


R1, R2, T1, T2, INITIAL = schedule()
STATIC, EPHEMERAL = [labels(s, 32) for s in ("responder static", "responder ephemeral")]
CLIENT_PUBLIC = labels(public("client ephemeral"), 32)
SERVER_PUBLIC = labels(public("responder static"), 32)
BINDING, DEPLOY_HASH = labels("offer binding", 32), labels("deployment digest", 32)
H_BIND, H_INITIAL = labels(INITIAL[1], 32), labels(INITIAL, 32)
FIRST, REPLY = R1[2], R2[2]
STATE1, STATE2 = [labels(step[0], 32) + labels(step[1], 32) for step in (R1, R2)]
CAP = Opaque("valid nonzero evidence allocation capacity")


@dataclass(frozen=True)
class Extents:
    """A word-valued function enumerating one complete public length domain."""

    values: tuple

    def op(self, other, fn):
        return Extents(tuple(fn(i, other) & MASK for i in self.values))

    def __add__(self, other):
        return self.op(other, add)

    def __sub__(self, other):
        return self.op(other, sub)

    def __and__(self, other):
        return self.op(other, and_)

    def __rshift__(self, other):
        return self.op(other, rshift)


class Owner(FinishMachine):
    def __init__(self):
        super().__init__(8)
        self.areas.update(
            stack=(-16384, 0x900),
            cipher=(0, 32),
            stream=(0, 4),
            offer=(0, 16560),
            incoming=(0, 61466),
            private=(0, 16401),
            reply=(0, 61450),
            cipherout=(0, 61466),
        )
        self.absolute_reads.update(
            {
                (0x200400, 16): int.from_bytes(NAME[:16], "little"),
                (0x2006A0, 16): int.from_bytes(NAME[16:], "little"),
                (RNG_TABLE + 24, 8): NSM_FILL,
                (CIPHER_TABLE + 32, 8): CIPHER_SET,
                (CIPHER_TABLE + 48, 8): DECRYPT,
            }
        )

    def value(self, reg):
        return super().value({"fp": "x29", "lr": "x30"}.get(reg, reg))

    def condition(self, cc):
        a, b = self.flags
        if isinstance(a, Extents) or isinstance(b, Extents):
            compare = {"hi": gt, "hs": ge, "lo": lt, "ls": le, "eq": eq, "ne": ne}[cc]
            if isinstance(a, Extents) and isinstance(b, Extents):
                require(
                    len(a.values) == len(b.values),
                    "mixed independent lengths at one comparison",
                )
                values = {compare(i, j) for i, j in zip(a.values, b.values)}
            elif isinstance(a, Extents):
                require(isinstance(b, int), "unknown right operand for variable length")
                values = {compare(i, b) for i in a.values}
            else:
                require(isinstance(a, int), "unknown left operand for variable length")
                values = {compare(a, j) for j in b.values}
            require(
                len(values) == 1, "different native control flow for admitted lengths"
            )
            return values.pop()
        if a == CAP and b == MASK and cc in ("eq", "ne"):
            return cc == "ne"
        return super().condition(cc)

    def instruction(self, i):
        op = i.mnemonic

        def reg(k):
            return register(i, i.operands[k])

        def val(k):
            return self.operand(i, i.operands[k])

        if op == "adrp":
            self.put(reg(0), val(1))
            return i.address + 4
        if op == "cmn":
            self.flags = (val(0), (-val(1)) & MASK)
            return i.address + 4
        if op == "ccmp":
            require(i.op_str == "w10, w9, #2, lo", "unexpected config bounds")
            self.flags = (val(0), val(1)) if self.condition("lo") else (1, 0)
            return i.address + 4
        if op == "sturb":
            m = i.operands[1].mem
            require(not m.index and not i.writeback, "unknown byte access")
            self.write(
                plus(self.value(i.reg_name(m.base)), m.disp), 1, self.value(reg(0))
            )
            return i.address + 4
        if op == "cbz" and (isinstance(val(0), A) or val(0) == CAP):
            return i.address + 4
        return super().instruction(i)


def run(code, extent, wire_length=40):
    m = Owner()
    W = A("stack")
    P = W.plus(0x40)
    socket = A("stream")
    m.write(W.plus(0x138), 8, socket)
    m.write(W.plus(0x28), 8, A("offer"))
    m.write(W.plus(0x38), 8, A("incoming"))
    m.put("x21", A("private"))
    m.put("x22", A("reply"))
    m.put("x23", A("cipherout"))
    m.put("x29", W.plus(0x820))
    for off, v in [
        (0, A("nsm")),
        (8, A("rng")),
        (16, RNG_TABLE),
        (24, A("dh")),
        (32, 0xBAE3E8),
        (40, A("sha")),
        (48, A("cipher")),
        (56, CIPHER_TABLE),
    ]:
        m.write(P.plus(off), 8, v)

    def bytes_at(addr, n):
        return octets(m.read(addr, n), n)

    def equals(addr, value, msg):
        require(bytes_at(addr, len(value)) == tuple(value), msg)

    def args(*vals):
        return tuple(m.value("x" + str(i)) for i in range(len(vals))) == vals

    def leaf():
        return m.external_return(pc)

    def write(addr, data):
        m.write(addr, len(data), tuple(data))

    config_input = (
        b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0"
        + NAME
        + struct.pack(">II", 16392, 61440)
    )
    config = hashlib.sha256(config_input).digest()
    write(W.plus(0x80 + 96), config)
    deployment = bytes_at(W.plus(0x80), 128)
    challenge = bytes_at(W.plus(0x140), 32)
    provider = bytes_at(P.plus(8), 56)
    copies = []
    calls = []
    seen = []
    nsms = 0
    publics = 0
    pc = 0xB05984
    for instruction_count in range(5000):
        x = m.x
        if pc == CONSTRUCTOR:
            require(args(P, x["x1"], x["x2"], x["x3"]), "constructor provider")
            equals(x["x1"], STATIC, "constructor private seed")
            equals(x["x2"], SERVER_PUBLIC, "constructor supplied key")
            equals(x["x3"], BINDING, "constructor binding")
            constructor_out = x["x8"]
            seen.append("constructor")
        if pc == 0xB0E724:
            equals(constructor_out, provider, "constructor provider bytes")
            equals(
                constructor_out.plus(56),
                tuple(NAME) + H_INITIAL + STATIC + SERVER_PUBLIC + BINDING,
                "constructor returned context",
            )
            require(
                m.read(constructor_out.plus(331), 1) == 4
                and m.read(constructor_out.plus(400), 1) == 1,
                "constructor stage or success",
            )
            require(m.read(P.plus(8), 8) == 0, "constructor failed to consume provider")
            original_context = bytes_at(constructor_out, 408)
        if pc == 0xB059A0:
            returned = W.plus(0x570)
            equals(
                returned.plus(24),
                original_context,
                "server::start substituted constructor context",
            )
            original_started = bytes_at(returned, 632)
        if pc == 0xB059C0:
            equals(
                W.plus(0x160),
                original_started,
                "worker retained incomplete start result",
            )
        if pc == 0xB05C14:
            finished = W.plus(0x570)
            equals(finished, original_started, "worker resumed different Started")
            equals(finished.plus(24), provider, "worker Started provider")
            equals(
                finished.plus(80),
                tuple(NAME) + H_INITIAL + STATIC + SERVER_PUBLIC + BINDING,
                "worker Started CK/H, seed, key or binding",
            )
            require(
                m.read(finished.plus(355), 1) == 4 and m.read(finished, 8) == CAP,
                "worker Started stage or owner",
            )
            equals(W.plus(0x3E0), FIRST, "worker first handshake read")
            require(m.value("x25") == 48, "wrong worker handshake length")
            seen.append("worker finish")
        if pc == MEMCPY:
            copies.append(x["x2"])
        if pc not in (
            0xB4C80C,
            0xB4C79C,
            0xB4C898,
            DIGEST,
            PUBLIC,
            HASH,
            NSM_FILL,
            EVIDENCE,
            ENCODE,
            WRITE_ALL,
            FRAME,
            READ,
            WRITE,
            SPLIT,
            DEALLOCATE,
            0xB06554,
            CIPHER_SET,
            DECRYPT,
        ):
            require(pc in code, f"unknown native PC {pc:#x}")
            try:
                pc = m.instruction(code[pc])
            except Exception as e:
                raise ValueError(
                    f"{pc:#x} {code[pc].mnemonic} {code[pc].op_str}: {e}"
                ) from e
            continue
        lr = x["x30"]
        calls.append((pc, lr))
        if pc == 0xB4C80C:
            require(args(16392, 61440), "configuration limits")
            write(x["x8"], config_input)
        elif pc == 0xB4C79C:
            equals(x["x0"], deployment, "deployment preimage")
            write(x["x8"], tuple(b"zdr-tee/deployment-identity/v1\0") + deployment)
        elif pc == 0xB4C898:
            equals(x["x0"], challenge, "challenge preimage")
            equals(x["x1"], SERVER_PUBLIC, "binding public input")
            equals(x["x2"], DEPLOY_HASH, "binding deployment input")
            write(
                x["x8"],
                tuple(b"confined-tee/attested-channel/v1\0" + NAME)
                + challenge
                + SERVER_PUBLIC
                + DEPLOY_HASH,
            )
        elif pc == DIGEST:
            name, n, value = {
                0xB0E498: ("configuration", 99, config),
                0xB0E6E8: ("deployment", 159, DEPLOY_HASH),
                0xB0E70C: ("binding", 161, BINDING),
            }[lr]
            require(x["x2"] == n, "digest size")
            equals(
                x["x1"],
                {
                    "configuration": config_input,
                    "deployment": tuple(b"zdr-tee/deployment-identity/v1\0")
                    + deployment,
                    "binding": tuple(b"confined-tee/attested-channel/v1\0" + NAME)
                    + challenge
                    + SERVER_PUBLIC
                    + DEPLOY_HASH,
                }[name],
                "digest input",
            )
            write(x["x0"], value)
        elif pc == NSM_FILL:
            require(args(A("rng"), x["sp"], 32), "original RNG object or output")
            nsms += 1
            require(nsms <= 2, "unexpected entropy call")
            write(x["x1"], STATIC if nsms == 1 else EPHEMERAL)
        elif pc == PUBLIC:
            publics += 1
            require(publics <= 2, "unexpected public method")
            equals(x["x0"], provider, "public method provider")
            equals(x["x1"], STATIC, "public uses generated seed")
            write(x["x8"], SERVER_PUBLIC)
        elif pc == HASH:
            equals(x["x0"], provider, "hash provider")
            require(x["x2"] == x["x4"] == 32, "hash lengths")
            if lr == 0xB08168:
                equals(x["x1"], NAME, "initial CK")
                equals(x["x3"], BINDING, "constructor hashes binding")
                value = H_BIND
            else:
                require(lr == 0xB08188, "wrong hash site")
                equals(x["x1"], H_BIND, "prior binding digest")
                equals(x["x3"], SERVER_PUBLIC, "constructor hashes static public")
                value = H_INITIAL
            write(x["x8"], value)
        elif pc == EVIDENCE:
            require(x["x0"] == A("nsm"), "attestation object")
            equals(x["x1"], BINDING, "requested NSM binding")
            m.write(x["x8"], 8, CAP)
            m.write(x["x8"].plus(8), 8, A("evidence"))
            m.write(x["x8"].plus(16), 8, extent)
        elif pc == ENCODE:
            require(
                x["x0"] == A("offer")
                and x["x1"] == extent + 176
                and m.read(x["x2"], 8) == A("evidence")
                and m.read(x["x2"].plus(8), 8) == extent,
                "offer evidence slice",
            )
            equals(
                x["x2"].plus(16), SERVER_PUBLIC, "offer key differs from constructor"
            )
            equals(x["x2"].plus(48), deployment, "offer deployment differs")
        elif pc == WRITE_ALL:
            require(m.read(x["x0"], 8) == socket, "offer uses wrong socket")
            if lr == 0xB05A50:
                require(x["x2"] == 4, "offer frame header")
            else:
                require(
                    lr == 0xB05A68
                    and x["x1"] == A("offer")
                    and x["x2"] == extent + 176,
                    "offer frame body",
                )
        elif pc == FRAME:
            require(x["x1"] == socket, "frame uses wrong worker borrow")
            if lr == 0xB05A90:
                require(
                    x["x2"] == W.plus(0x3E0) and x["x3"] == x["x4"] == 48,
                    "first-flight frame ABI",
                )
                write(x["x2"], FIRST)
                n = 48
            else:
                require(
                    lr == 0xB05C90
                    and x["x2"] == A("incoming")
                    and x["x3"] == x["x4"] == 61466,
                    "application frame ABI",
                )
                n = wire_length
            m.write(x["x0"], 1, 0)
            m.write(x["x0"].plus(8), 8, n)
        elif pc == READ:
            equals(x["x1"], provider, "reader owner")
            equals(x["x2"], tuple(NAME) + H_INITIAL, "reader constructor CK/H")
            equals(x["x3"], STATIC, "reader constructor seed")
            require(
                x["x4"] == W.plus(0x3E0) and x["x5"] == 48, "reader socket wire address"
            )
            equals(x["x4"], FIRST, "reader socket wire")
            m.write(x["x0"], 1, 1)
            write(x["x0"].plus(1), CLIENT_PUBLIC)
            write(x["x2"], STATE1)
        elif pc == WRITE:
            equals(x["x0"], provider, "writer provider")
            equals(x["x1"], STATE1, "writer state from first read")
            equals(x["x2"], EPHEMERAL, "writer seed")
            equals(x["x3"], CLIENT_PUBLIC, "writer authenticated peer")
            write(x["x1"], STATE2)
            write(x["x4"], REPLY)
        elif pc == SPLIT:
            require(x["x3"] == 0, "incorrect split role")
            equals(x["x1"], provider, "split provider")
            equals(x["x2"], STATE2, "split state")
            write(x["x0"], T2 + T1)
            m.write(x["x2"], 64, 0)
        elif pc == DEALLOCATE:
            require(args(A("evidence"), CAP, 1), "unexpected significant deallocation")
        elif pc == 0xB06554:
            require(args(socket, W.plus(0x410), 48, 48), "reply sent on wrong socket")
            equals(x["x1"], REPLY, "replied handshake bytes")
            equals(W.plus(0x570), T2 + T1, "installed transport keys")
            equals(W.plus(0x570 + 224), provider, "installed provider")
        elif pc == CIPHER_SET:
            require(
                x["x0"] == A("cipher") and x["x1"] == W.plus(0x570 + 32),
                "non-receive key install",
            )
            equals(x["x1"], T1, "receive key differs from split")
            # Execute the actual setter instead of summarizing the key copy.
            pc = m.instruction(code[pc])
            continue
        elif pc == DECRYPT:
            equals(x["x0"], T1, "decrypt method object lacks first split output")
            require(
                x["x0"] == A("cipher")
                and x["x1"] == x["x3"] == 0
                and x["x4"] == A("incoming")
                and x["x5"] == wire_length
                and x["x6"] == A("private")
                and x["x7"] == wire_length - 16,
                "wrong transport arguments",
            )
            seen.append("worker receives under first split output")
            break
        target = pc
        pc = leaf()
        if target == NSM_FILL:
            m.put("w0", 255)
        if target in (WRITE_ALL, WRITE):
            m.put("w0", 1)
        if target == 0xB06554:
            m.put("w0", 255)
    else:
        raise ValueError("no first application decrypt")
    require(
        seen
        == ["constructor", "worker finish", "worker receives under first split output"]
        and nsms == publics == 2,
        "missing native call",
    )
    return {
        "steps": instruction_count + 1,
        "copy_lengths": copies,
        "seen": seen,
        "callees": [f"{k:#x}/{v:#x}" for k, v in calls],
    }
