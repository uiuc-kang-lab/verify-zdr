#!/usr/bin/env python3
"""Check the signed-offer caller's two SEC 1 point widths on the selected ELF."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import struct
import sys

from triton import AST_NODE, SOLVER, SOLVER_STATE

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CALLER = ROOT / "proof/client-approval/approval.py"
PARENT = CALLER.with_name("evidence.json")
PARENT_HASH = "b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706"
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
WIDTHS = (49, 97)
CASES = ("approve", "signature_rejected")
VERIFIER = 0x38F3EC
RETURN = 0x3831AC
ANCHORS = (
    "self.a.bvule(self.bv(97), self.clen - point_off),",
    'self.words(out, 0 if self.scenario == "pki_rejected" else self.pub, 97)',
    '"COSE signature",\n                self.provider + self.bv(16),\n                self.pub,\n                97,',
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def expect(test, message):
    if not test:
        raise ValueError(message)


def checked_bytes(path, digest):
    data = path.read_bytes()
    expect(sha(data) == digest, f"different pinned input {path.name}")
    return data


def stage(source):
    staged = source
    for anchor in ANCHORS:
        expect(staged.count(anchor) == 1, "missing or repeated width anchor")
        staged = staged.replace(anchor, anchor.replace("97", "POINT_WIDTH"))
    expect(staged.count("POINT_WIDTH") == 3 and staged.replace("POINT_WIDTH", "97") == source,
           "width substitution failed to restore the frozen caller")
    return staged


class Handoff:
    """Extra observations on the inherited caller execution and its helper contracts."""

    frame_complete = False

    def check_helper_output(self, addr, size):
        if self.frame_complete:
            region = self.locate(addr.evaluate(), size)
            expect(region and region.writable, "summary wrote outside writable storage")
            self.add("summary writes its own storage", addr,
                     region.pointer + self.bv(addr.evaluate() - region.witness))

    def words(self, addr, *values):
        self.check_helper_output(addr, 8 * len(values))
        super().words(addr, *values)

    def write(self, addr, values):
        self.check_helper_output(addr, len(values))
        super().write(addr, values)

    def call(self, pc):
        received_offer = pc == 0x533AB4 and self.word("x30").evaluate() == 0x382BD0
        if pc == VERIFIER:
            expect(self.frame_complete, "signature check before the modeled public offer read")
            expect(self.contracts.count("PKI") == 1 and self.contracts.count("SHA384") == 1,
                   "signature check without its path and hash results")
            self.add("signature return site", self.word("x30"), RETURN)
            self.add("borrowed certified point", self.word("x1"), self.pub)
            self.add("path key width", self.word("x2"), self.point_width)
            self.add("input signature pointer", self.word("x4"), self.doc + self.n - self.bv(96))
            self.add("input signature width", self.word("x5"), 96)
            self.bytes_at("input signature bytes", self.word("x4"), self.scalars[0] + self.scalars[1])
            self.bytes_at("hash-result bytes", self.word("x3"), self.digest384)
        handled = super().call(pc)
        if received_offer:
            expect(not self.frame_complete and handled, "unexpected complete offer read")
            self.frame_complete = True
        return handled

    def prove_conditions(self):
        # Pin the actual concrete representatives only for this SAT query.
        # The predecessor's UNSAT queries use the unrestricted domain.
        witness = self.a.land(self.domain)
        variables = self.a.search(witness, AST_NODE.VARIABLE)
        constraints = [self.a.equal(v, self.bv(v.evaluate(), v.getBitvectorSize())) for v in variables]
        example = self.a.land([witness, *constraints])
        self.witness_sat = {}
        for name, solver in (("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)):
            self.t.setSolver(solver)
            _, status, _ = self.t.getModel(example, status=True, timeout=15000)
            expect(status == SOLVER_STATE.SAT, name + " did not establish the concrete witness")
            self.witness_sat[name] = "sat"
        return super().prove_conditions()


def caller_type(staged, width):
    expect(width in WIDTHS, "unsupported width")
    namespace = {"POINT_WIDTH": width, "__file__": str(CALLER), "__name__": "staged_approval"}
    exec(compile(staged, str(CALLER), "exec"), namespace)
    return type("Caller", (Handoff, namespace["Approval"]), {"point_width": width})


def mutation(image, pc, original, replacement, machine):
    # Translate a checked instruction in an executable PT_LOAD only.
    expect(machine.static(pc, 4, 5) == struct.pack("<I", original), "changed mutation site")
    segments = [(addr, off) for addr, _, off, size, flags in machine.segments
                if flags == 5 and addr <= pc <= addr + size - 4]
    [(addr, off)] = segments
    result = bytearray(image)
    struct.pack_into("<I", result, off + pc - addr, replacement)
    return bytes(result)


def controls(image, Caller, width, machine):
    from request_execution import Counterexample

    other = 97 if width == 49 else 49
    changes = (
        ("forced_other_point_width", 0x3830B8, 0xF945C7E8, 0xD2800008 | (other << 5), "path key width"),
        ("swapped_key_descriptor", 0x383198, 0xA94007E2, 0xA9400BE1, "borrowed certified point"),
        ("shifted_digest", 0x3831A0, 0x913C03E3, 0x913C07E3, "hash-result bytes"),
        ("swapped_signature_descriptor", 0x38319C, 0xA94117E4, 0xA94113E5, "input signature pointer"),
    )
    results = {}
    for name, pc, old, new, reason in changes:
        damaged = mutation(image, pc, old, new, machine)
        try:
            Caller(damaged, "signature_rejected").run()
        except Counterexample as exc:
            expect(reason in str(exc), f"{name} failed an unexpected obligation: {exc}")
        else:
            raise ValueError(f"undetected semantic control: {name}")
        results[name] = {"pc": hex(pc), "obligation": reason}
    return results


def verify(client):
    parent = json.loads(checked_bytes(PARENT, PARENT_HASH))
    proof = parent["checked_result"]
    expect(proof["client_sha256"] == CLIENT and proof["triton_version"] == version("triton-library"),
           "different client or solver runtime")
    image = checked_bytes(client, CLIENT)
    for name, bound in parent["source_sha256"].items():
        if name.endswith(".py") or name.endswith("request-requirements.txt"):
            checked_bytes(ROOT / name, bound)
    source = checked_bytes(CALLER, parent["source_sha256"]["proof/client-approval/approval.py"]).decode()
    staged = stage(source)
    sys.path[:0] = [str(CALLER.parent), str(ROOT / "proof/nsm-issuer")]
    results = {}
    for width in WIDTHS:
        Caller = caller_type(staged, width)
        cases = {}
        for case in CASES:
            run = Caller(image, case)
            result = run.run()
            expect(run.steps.count(VERIFIER) == 1 and run.steps.count(RETURN) == 1,
                   "borrowed signature handoff did not occur exactly once")
            expected = proof["verdicts"][case]
            for field in ("endpoint", "steps", "instruction_trace_sha256", "calls"):
                expect(result[field] == expected[field], "caller path diverged at " + field)
            cases[case] = {key: value for key, value in result.items() if key != "calls"}
            cases[case]["witness"] = run.witness_sat
        results[str(width)] = {"cases": cases, "semantic_controls": controls(image, Caller, width, run)}
    return {"schema": 1, "client_sha256": CLIENT, "parent_evidence_sha256": PARENT_HASH,
            "parent_source_sha256": sha(source.encode()), "staged_source_sha256": sha(staged.encode()),
            "checker_sha256": sha(Path(__file__).read_bytes()), "triton": version("triton-library"),
            "signature_call": "0x3831a8", "callee": hex(VERIFIER), "return": hex(RETURN), "widths": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--check", action="store_true", help="compare against the frozen evidence")
    args = parser.parse_args()
    evidence = verify(args.client)
    if args.check:
        expect(evidence == json.loads((HERE / "evidence.json").read_bytes()), "evidence differs")
        print("Verified both caller widths, four full native paths, and eight semantic controls.")
    else:
        print(json.dumps(evidence, sort_keys=True, indent=2))
