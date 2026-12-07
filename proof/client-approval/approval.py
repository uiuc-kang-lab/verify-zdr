"""The selected client's native offer, verifier call arguments, policy and Noise gate."""

from collections import defaultdict
import hashlib
from pathlib import Path
import struct
import sys
from triton import (
    AST_NODE,
    SOLVER_STATE,
    CALLBACK,
    EXCEPTION,
    Instruction,
    MemoryAccess,
    SOLVER,
)

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "nsm-issuer"))
from request_execution import Request, Counterexample  # noqa: E402
from signature_range import ORDER  # noqa: E402

ENTRY = 0x382A44
POLICY = 0x52235C
BUILD = 0x513BDC
FIRST = 0x384EE8
FAILED = 0x3833D0
REJECT_AUTH = 0x383440
PLATFORM = b"aws-nitro-enclaves-v1"
NOISE = b"Noise_NK_25519_ChaChaPoly_SHA256"
CONFIG = b"confined-tee/config/v1\x00one-request\x00no-resume\x00no-early-data\x00"
DEPLOY = b"zdr-tee/deployment-identity/v1\x00"
BIND = b"confined-tee/attested-channel/v1\x00"
MEASURE = b"confined-nitro/pcr012/v1\0"
ROOT_ADDR = 0x22DF13
ROOT_SIZE = 533


class Approval(Request):
    def __init__(self, image, scenario="approve"):
        super().__init__(image)
        self.scenario = scenario
        self.contracts = []
        self.initialized = set()
        self.summaries = 0
        for name in [
            "sp",
            *(f"x{i}" for i in range(31)),
            *(f"q{i}" for i in range(32)),
            "n",
            "z",
            "c",
            "v",
        ]:
            self.t.symbolizeRegister(getattr(self.r, name), "incoming_" + name)
        self.t.addCallback(CALLBACK.GET_CONCRETE_MEMORY_VALUE, self.rom)
        self.stack = self.region("caller_stack", 0x55000000, 0x2000)
        self.sp = self.stack.pointer + self.bv(0x200)
        self.domain.append(self.a.equal(self.sp & self.bv(15), self.bv(0)))
        self.reg(self.r.sp, self.sp)
        self.serial = 0

    def place(self, name, size, writable=False):
        self.serial += 1
        return self.region(
            name, 0x60000000 + self.serial * 0x100000, size, writable
        ).pointer

    def read(self, p, n):
        return [
            self.t.getMemoryAst(MemoryAccess(p.evaluate() + i, 1)) for i in range(n)
        ]

    def write(self, p, vals):
        for i, b in enumerate(vals):
            self.mem(p.evaluate() + i, self.bv(b, 8) if isinstance(b, int) else b)
            self.initialized.add(p.evaluate() + i)

    def words(self, p, *values):
        for i, v in enumerate(values):
            node = self.bv(v) if isinstance(v, int) else v
            self.mem(p.evaluate() + i * 8, node)
            self.initialized.update(
                range(p.evaluate() + 8 * i, p.evaluate() + 8 * i + 8)
            )

    def arbitrary(self, name, n):
        return [self.symbol(name + str(i), (i * 19 + 5) % 256, 8) for i in range(n)]

    def bytes_at(self, label, p, vals):
        for x, y in zip(self.read(p, len(vals)), vals):
            self.add(label, x, y)

    def args(self, label, *values):
        for i, x in enumerate(values):
            if x is not None:
                self.add(label + " argument " + str(i), self.word("x" + str(i)), x)

    def rom(self, ctx, m):
        p = m.getAddress()
        w = m.getSize()
        if (
            self.steps
            and 0x56C2F0 <= self.steps[-1] < 0x56C2F0 + 396
            and self.stack.witness <= p < p + w <= self.stack.witness + self.stack.size
        ):
            for q in range(p, p + w):
                if q not in self.initialized:
                    self.mem(
                        q, self.symbol("unconstrained_copied_padding_" + str(q), 0, 8)
                    )
                    self.initialized.add(q)
        if any(
            a <= p < p + w <= a + sz and fl == 4 for a, _, _, sz, fl in self.segments
        ):
            ctx.setConcreteMemoryAreaValue(p, self.static(p, w, 4), False)
            self.initialized.update(range(p, p + w))
            self.immutable.update(range(p, p + w))

    def be(self, n, width):
        return [self.a.extract(i * 8 + 7, i * 8, n) for i in reversed(range(width))]

    def setup(self):
        self.offer = self.place("received_offer", 176 + 12262)
        self.n = self.symbol("evidence_length", 4396)
        self.domain.extend(
            [self.a.bvuge(self.n, self.bv(364)), self.a.bvule(self.n, self.bv(12262))]
        )
        self.key = self.arbitrary("offered_public_", 32)
        self.deployment = self.arbitrary("deployment_", 128)
        self.c = self.arbitrary("challenge_", 32)
        self.identity = self.arbitrary("hashed_deployment_", 32)
        self.binding = self.arbitrary("hashed_binding_", 32)
        self.pcrs = self.arbitrary("parsed_pcrs_", 144)
        self.measurement = self.arbitrary("hashed_pcrs_", 32)
        self.challenge = self.place("challenge", 32)
        self.write(self.challenge, self.c)
        self.policy = self.place("trusted_policy", 40)
        d = self.place("expected_deployment", 128)
        self.expected_measure = self.place("expected_measurement", 32)
        self.write(self.expected_measure, self.measurement)
        policy_deployment = list(self.deployment)
        if self.scenario.startswith("deployment_"):
            off = int(self.scenario[-1]) * 32
            alt = self.arbitrary("different_policy_component_", 32)
            self.t.setConcreteVariableValue(alt[7].getSymbolicVariable(), 237)
            self.domain.append(
                self.a.lor(
                    [
                        self.a.distinct(x, y)
                        for x, y in zip(alt, self.deployment[off : off + 32])
                    ]
                )
            )
            policy_deployment[off : off + 32] = alt
            policy_deployment[off + 32 :] = self.arbitrary(
                "unchecked_later_deployment_", 128 - off - 32
            )
        self.write(d, policy_deployment)
        platform = self.place("trusted_platform_bytes", 21)
        self.write(platform, PLATFORM)
        self.words(self.policy, platform, 21, self.expected_measure, 32, d)
        self.provider = self.place("attested_provider", 32, True)
        self.resolver = self.symbol("resolver_data", 1)
        self.domain.append(self.a.distinct(self.resolver, self.bv(0)))
        self.method = self.symbol("resolver_methods", 0x300000)
        self.words(self.provider, self.resolver, self.method)
        self.primitives = self.arbitrary("native_primitive_handles_", 64)
        # A present provider has a non-null first machine word.
        handle = self.symbol("first_resolved_handle", 1)
        self.domain.append(self.a.distinct(handle, self.bv(0)))
        self.primitives[:8] = [
            self.a.extract(8 * i + 7, 8 * i, handle) for i in range(8)
        ]
        self.receive = self.place("stream_handle", 8)
        self.stream = self.place("tcp_stream", 8)
        self.words(self.receive, self.stream)
        self.result = self.place("connection_result", 512, True)
        self.wire_header = (
            list(b"ZTO1")
            + self.key
            + self.deployment
            + list(struct.pack(">II", 16392, 61440))
            + self.be(self.n, 4)
        )
        self.reg(self.r.sp, self.sp + self.bv(0x11E0))
        for i, x in enumerate(
            [
                self.receive,
                self.provider,
                self.policy,
                self.challenge,
                self.offer,
                self.bv(176 + 12262),
            ]
        ):
            self.reg(getattr(self.r, "x" + str(i)), x)
        self.reg(self.r.x8, self.result)
        self.words(self.sp + self.bv(0x180), self.symbol("initial_stack_probe", 0))
        self.doc = self.offer + self.bv(176)
        # For the canonical outer COSE encoding, the real decoder computes these
        # three slices from the wire. The lower payload parser returns a leaf
        # certificate within that retained payload.
        self.prot, self.protlen = self.doc + self.bv(2), self.bv(4)
        self.payload, self.plen = self.doc + self.bv(10), self.n - self.bv(108)
        self.map_head = self.symbol("payload_map_initial_byte", 0xA9, 8)
        self.domain.append(
            self.a.equal(self.map_head & self.bv(0xE0, 8), self.bv(0xA0, 8))
        )
        self.sig, self.slen = self.doc + self.n - self.bv(96), self.bv(96)
        self.scalars = [self.arbitrary("raw_" + name, 48) for name in ("r", "s")]
        self.scalar_ok = []
        for octets in self.scalars:
            value = self.a.concat(octets)
            valid = self.a.land(
                [
                    self.a.distinct(value, self.bv(0, 384)),
                    self.a.bvult(value, self.bv(int.from_bytes(ORDER, "big"), 384)),
                ]
            )
            if self.scenario == "invalid_scalar" and not self.scalar_ok:
                for octet in octets:
                    self.t.setConcreteVariableValue(octet.getSymbolicVariable(), 0)
                self.domain.append(self.a.lnot(valid))
            else:
                self.domain.append(valid)
            self.scalar_ok.append(valid)
        cert_off = self.symbol("certificate_offset_in_payload", 300)
        self.clen = self.symbol("leaf_der_length", 700)
        self.domain.extend(
            [
                self.a.bvule(cert_off, self.plen),
                self.a.bvule(self.clen, self.plen - cert_off),
            ]
        )
        self.cert = self.payload + cert_off
        point_off = self.symbol("certified_key_offset_in_leaf", 120)
        self.domain.extend(
            [
                self.a.bvule(point_off, self.clen),
                self.a.bvule(self.bv(97), self.clen - point_off),
            ]
        )
        self.pub = self.cert + point_off
        self.cab = self.place("parsed_cabundle_vector", 256)
        self.cap = self.symbol("cabundle_capacity", 4)
        self.count = self.symbol("cabundle_length", 4)
        self.domain.extend(
            [
                self.a.bvugt(self.count, self.bv(0)),
                self.a.bvule(self.count, self.cap),
                self.a.bvule(self.cap, self.bv(16)),
            ]
        )
        self.signing = self.place("cose_signing_bytes", 32768)
        self.signlen = self.plen + self.bv(21)
        self.signcap = self.symbol("signing_allocation_capacity", 8192)
        self.domain.extend(
            [
                self.a.bvule(self.signlen, self.signcap),
                self.a.bvule(self.signcap, self.bv(32768)),
            ]
        )
        self.digest384 = self.arbitrary("signed_digest_", 48)
        self.tsec = self.symbol("valid_clock_seconds", 1680004560)
        self.ms = self.symbol("attestation_timestamp_ms", 1680004560937)
        self.now_ms = self.symbol("clock_milliseconds", 1680004560000)
        self.domain.append(self.a.equal(self.now_ms, self.tsec * self.bv(1000)))
        now = self.now_ms
        ts = self.ms
        self.domain.extend(
            [
                self.a.bvugt(self.ms, self.bv(0)),
                self.a.bvule(self.tsec, self.bv((2**64 - 1) // 1000)),
                self.a.ite(
                    self.a.bvugt(ts, now),
                    self.a.bvule(ts - now, self.bv(30000)),
                    self.a.bvule(now - ts, self.bv(300000)),
                ),
            ]
        )
        self.reg(self.r.pc, self.bv(ENTRY))

    def access(self, m, write):
        addr = m.getAddress()
        # The last two byte-string header bytes move with the envelope length.
        # Check each native load against that symbolic position, including width.
        if (
            hasattr(self, "sig")
            and not write
            and self.sig.evaluate() - 2 <= addr < self.sig.evaluate()
        ):
            if addr + m.getSize() > self.sig.evaluate():
                raise ValueError("unexpected tail read")
            self.add(
                "CBOR suffix address",
                m.getLeaAst(),
                self.sig - self.bv(self.sig.evaluate() - addr),
            )
            return
        super().access(m, write)

    def ordinary(self, name, ret):
        self.contracts.append(name)
        lr = self.word("x30")
        sp = self.word("sp")
        self.add(name + " return PC", lr, ret)
        self.havoc(name + str(self.summaries))
        self.summaries += 1
        self.reg(self.r.pc, lr)
        # Caller-saved stack below SP can be overwritten by the callee.
        for p in list(self.initialized):
            if self.stack.witness <= p < sp.evaluate():
                self.initialized.remove(p)

    def call(self, pc):
        lr = self.word("x30").evaluate()
        out = self.word("x8")
        s = self.sp
        if pc in (0x533B48, 0x533AB4):
            buf, extent = {
                0x382AC4: (s + self.bv(0x60), self.bv(4)),
                0x382B08: (self.challenge, self.bv(32)),
                0x382B54: (s + self.bv(0x60), self.bv(4)),
                0x382BD0: (self.offer, self.n + self.bv(176)),
            }[lr]
            self.args("framed TCP", self.stream, buf, extent)
            if pc == 0x533B48:
                self.bytes_at(
                    "sent challenge frame",
                    buf,
                    [0, 0, 0, 32] if lr == 0x382AC4 else self.c,
                )
            elif lr == 0x382B54:
                self.write(buf, self.be(self.n + self.bv(176), 4))
            elif lr == 0x382BD0:
                self.write(buf, self.wire_header)
                self.write(
                    self.doc,
                    list(bytes.fromhex("8444a1013822a059")) + self.be(self.plen, 2),
                )
                self.write(self.payload, [self.map_head])
                self.write(self.sig - self.bv(2), [0x58, 0x60])
                self.write(self.sig, self.scalars[0] + self.scalars[1])
            else:
                raise ValueError("unexpected TCP source")
            self.ordinary("TCP write" if pc == 0x533B48 else "TCP read", lr)
            self.reg(self.r.x0, self.bv(0))
            self.reg(self.r.x1, extent)
        elif pc == 0x513C90:
            forms = {
                0x382D00: (
                    s + self.bv(0x670),
                    list(CONFIG + NOISE + struct.pack(">II", 16392, 61440)),
                    self.deployment[96:],
                    0x6E0,
                ),
                0x382F2C: (
                    s + self.bv(0x700),
                    list(DEPLOY) + self.deployment,
                    self.identity,
                    0x7A0,
                ),
                0x382F50: (
                    s + self.bv(0xF70),
                    list(BIND + NOISE) + self.c + self.key + self.identity,
                    self.binding,
                    0x7C0,
                ),
            }
            src, preimage, result, off = forms[lr]
            self.args("SHA256", src, len(preimage))
            self.add("digest out", out, s + self.bv(off))
            self.bytes_at("hash preimage", src, preimage)
            self.ordinary("SHA256", lr)
            self.write(out, result)
        elif pc == 0x38FAAC:
            self.args("clock", self.provider + self.bv(16))
            self.ordinary("clock", 0x382F5C)
            self.reg(self.r.x0, self.bv(1))
            self.reg(self.r.x1, self.tsec)
        elif pc == 0x523EEC:
            self.args("COSE envelope", self.doc, self.n)
            self.add("envelope out", out, s + self.bv(0xB80))
            return False
        elif pc == 0x521AF0:
            self.args("Nitro claims", self.payload, self.plen)
            self.add("claims out", out, s + self.bv(0xB80))
            self.ordinary("Nitro claims", 0x382FAC)
            self.words(
                out, self.cap, self.cab, self.count, self.cert, self.clen, self.ms
            )
            self.write(out + self.bv(48), self.pcrs + self.report)
        elif pc == 0x389894:
            self.add("PKI key descriptor result address", out, s + self.bv(0xB80))
            self.args(
                "PKI",
                self.provider + self.bv(16),
                ROOT_ADDR,
                ROOT_SIZE,
                self.cert,
                self.clen,
                s + self.bv(0x9E0),
                self.tsec,
            )
            self.add(
                "cabundle pointer",
                self.at_pointer("cab descriptor", s + self.bv(0x9E8), 8),
                self.cab,
            )
            self.ordinary("PKI", 0x3830AC)
            self.words(out, 0 if self.scenario == "pki_rejected" else self.pub, 97)
        elif pc == 0x5212AC:
            self.add(
                "signing structure descriptor result address", out, s + self.bv(0xB80)
            )
            self.args(
                "COSE signing structure",
                self.prot,
                self.protlen,
                self.payload,
                self.plen,
            )
            self.ordinary("COSE signing structure", 0x3830D8)
            self.words(out, self.signcap, self.signing, self.signlen)
        elif pc == 0x38F7FC:
            self.add("optional SHA384 digest result address", out, s + self.bv(0xB80))
            self.args("SHA384", self.provider + self.bv(16), self.signing, self.signlen)
            self.ordinary("SHA384", 0x383100)
            self.write(out, [1] + self.digest384)
        elif pc == 0x38B0C8:
            if lr == 0x38313C:
                self.args("free signing bytes", self.signing, self.signcap, 1)
            elif lr == 0x38327C:
                self.args("free cabundle", self.cab, self.cap * self.bv(16), 8)
            else:
                raise ValueError("unexpected free")
            self.ordinary("deallocate", lr)
        elif pc == 0x51F008:
            self.args("signature components", self.sig, self.slen)
            return False
        elif pc == 0x51F140:
            if lr not in (0x383180, 0x383190):
                raise ValueError("unexpected P384 scalar")
            self.args(
                "P384 scalar", self.sig + self.bv(0 if lr == 0x383180 else 48), 48
            )
            idx = int(lr == 0x383190)
            self.bytes_at("native scalar input", self.word("x0"), self.scalars[idx])
            self.ordinary("linked scalar range", lr)
            self.reg(self.r.x0, self.a.ite(self.scalar_ok[idx], self.bv(1), self.bv(0)))
        elif pc == 0x38F3EC:
            self.args(
                "COSE signature",
                self.provider + self.bv(16),
                self.pub,
                97,
                s + self.bv(0xF00),
                self.sig,
                self.slen,
            )
            self.bytes_at("COSE signed digest", self.word("x3"), self.digest384)
            self.ordinary("COSE signature", 0x3831AC)
            self.reg(self.r.x0, self.bv(int(self.scenario != "signature_rejected")))
        elif pc == 0x38F8D0:
            self.add("measurement digest result address", out, s + self.bv(0xF00))
            self.args(
                "measurement SHA256",
                self.provider + self.bv(16),
                s + self.bv(0xB80),
                169,
            )
            self.bytes_at(
                "measurement SHA256 preimage",
                self.word("x1"),
                list(MEASURE) + self.pcrs,
            )
            self.ordinary("measurement SHA256", 0x383230)
            self.write(out, self.measurement)
        elif pc == 0x38B0C4:
            size = [21, 32][self.allocation_count]
            self.allocation_count += 1
            self.args("identity allocation", size, 1)
            area = self.place("staged_identity_" + str(size), size, True)
            self.ordinary("identity allocator", 0x51EF80)
            self.reg(self.r.x0, area)
        elif pc == 0x513038:
            self.add("resolved primitives result address", out, s - self.bv(0xB0))
            self.args("Noise resolver", self.resolver, self.method)
            self.ordinary("Noise primitive resolution", 0x513C18)
            self.write(out, self.primitives)
        else:
            return False
        return True

    def prove_conditions(self):
        # An obligation over register/byte variables is usually independent
        # of the other live objects. Proving it with only the assumptions whose
        # variables it mentions makes the counterexample query stronger.
        def variables(node):
            return frozenset(
                v.getSymbolicVariable().getId()
                for v in self.a.search(node, AST_NODE.VARIABLE)
            )

        facts = [variables(x) for x in self.domain]
        groups = defaultdict(list)
        for name, goal in self.claims:
            vs = variables(goal)
            subset = tuple(i for i, scope in enumerate(facts) if scope <= vs)
            groups[subset].append((name, goal))
        counts = {}

        def conjunction(nodes):
            return self.a.land(nodes) if len(nodes) > 1 else nodes[0]

        def query(chunk, hyp):
            goals = conjunction([n for _, n in chunk])
            terms = [self.domain[i] for i in hyp] + [self.a.lnot(goals)]
            _, status, _ = self.t.getModel(
                conjunction(terms), status=True, timeout=12000
            )
            if status == SOLVER_STATE.UNSAT:
                return 1
            if len(chunk) > 1:
                half = len(chunk) // 2
                return query(chunk[:half], hyp) + query(chunk[half:], hyp)
            if len(hyp) < len(self.domain):
                return query(chunk, tuple(range(len(self.domain))))
            if status == SOLVER_STATE.SAT:
                raise Counterexample("unproved " + chunk[0][0])
            raise ValueError(
                "solver did not decide " + chunk[0][0] + " " + str(chunk[0][1])[:200]
            )

        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            counts[name] = sum(
                query(chunk[i : i + 100], hyp)
                for hyp, chunk in groups.items()
                for i in range(0, len(chunk), 100)
            )
        return counts

    def run(self):
        self.setup()
        self.allocation_count = 0
        self.report = (
            self.binding
            if self.scenario != "binding_mismatch"
            else self.arbitrary("other_report_", 32)
        )
        if self.scenario == "binding_mismatch":
            self.t.setConcreteVariableValue(self.report[15].getSymbolicVariable(), 210)
            self.domain.append(
                self.a.lor(
                    [self.a.distinct(x, y) for x, y in zip(self.report, self.binding)]
                )
            )
        for _ in range(6000):
            pc = self.word("pc").evaluate()
            self.steps.append(pc)
            self.add("native control flow", self.word("pc"), pc)
            if pc in (REJECT_AUTH, FAILED, FIRST):
                break
            if pc == 0x383054:
                self.add("native seconds to milliseconds", self.word("x9"), self.now_ms)
                self.reg(self.r.x9, self.now_ms)
            if pc == BUILD:
                self.args(
                    "Noise constructor",
                    self.provider,
                    self.sp + self.bv(0x1060),
                    self.sp + self.bv(0x7C0),
                )
                self.add("Noise constructor return", self.word("x30"), 0x383394)
                self.bytes_at("approved recipient", self.word("x1"), self.key)
                self.bytes_at("approved report binding", self.word("x2"), self.report)
            if self.call(pc):
                continue
            ins = Instruction(pc, self.static(pc, 4, 5))
            if (
                self.t.processing(ins) != EXCEPTION.NO_FAULT
                or ins.getUndefinedRegisters()
            ):
                raise ValueError(str(ins))
            for m, _ in ins.getLoadAccess():
                self.access(m, False)
                if any(
                    p not in self.initialized
                    for p in range(m.getAddress(), m.getAddress() + m.getSize())
                ):
                    raise ValueError(
                        f"uninitialized native read {pc:#x} {m.getAddress():#x} {m.getSize()}"
                    )
            for m, _ in ins.getStoreAccess():
                self.access(m, True)
                self.initialized.update(
                    range(m.getAddress(), m.getAddress() + m.getSize())
                )
        else:
            raise ValueError("missing native verdict")
        target = (
            FAILED
            if self.scenario.startswith("deployment_")
            else {
                "signature_rejected": REJECT_AUTH,
                "pki_rejected": REJECT_AUTH,
                "invalid_scalar": REJECT_AUTH,
                "binding_mismatch": FAILED,
                "approve": FIRST,
            }[self.scenario]
        )
        self.add("expected authorization boundary", self.word("pc"), target)
        if target == FIRST:
            self.args(
                "original first flight",
                self.sp + self.bv(0x9E0),
                self.sp + self.bv(0x840),
                self.sp + self.bv(0x30),
            )
            record = self.word("x1")
            self.bytes_at("copied Noise static peer", record + self.bv(0x158), self.key)
            self.bytes_at("copied Noise prologue", record + self.bv(0x178), self.report)
            self.bytes_at("initial Noise stage", record + self.bv(0x198), [0])
            self.add("initiate return", self.word("x30"), 0x3833C4)
        elif target == FAILED:
            self.add(
                "policy rejection code",
                self.word("x0"),
                9 if self.scenario.startswith("deployment_") else 10,
            )
        for path in self.t.getPathConstraints():
            self.claims.append(("actual conditional branch", path.getTakenPredicate()))
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError("empty witness")
        batches = self.prove_conditions()
        return dict(
            endpoint=hex(target),
            conditions=len(self.claims),
            batches=batches,
            steps=len(self.steps),
            instruction_trace_sha256=hashlib.sha256(
                b"".join(
                    struct.pack("<Q", p) + self.static(p, 4, 5) for p in self.steps
                )
            ).hexdigest(),
            calls=self.contracts,
        )
