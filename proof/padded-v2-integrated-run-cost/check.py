"""Verify the entire cost trace of the original integrated serial controller."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
REQUEST = PROOF / "padded-causal-prompt-request/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENTS = {
    "padded-v2-reserved-serial-controller": "5f8616d89957afed1beb5f368a6e15cca9b6a21b82f96f9f8848dbc504d00c7c",
}
STRICT = ["--no-cheating", "--compile"]
MODULE = "integrated_run_cost"
SOURCE = HERE / "run_cost.rs"
MODULES = {
    "controller": PROOF / "padded-v2-streaming-prompt-controller/controller.rs",
    "serial_dispatch": PROOF / "padded-v2-serial-dispatch-cost/dispatch.rs",
    "response_choice": PROOF / "padded-v2-public-response-choice/response_choice.rs",
    "serial_controller": PROOF / "padded-v2-serial-public-controller/serial_controller.rs",
    "public_history": PROOF / "padded-v2-public-history-cost/public_history.rs",
    "serial_work": PROOF / "padded-v2-serial-controller-work/work.rs",
    "host_consult": PROOF / "padded-v2-serial-host-consult/consult.rs",
    "reserved_history": PROOF / "padded-v2-reserved-public-history/reserved.rs",
    "reserved_serial_controller": PROOF / "padded-v2-reserved-serial-controller/integrated.rs",
    MODULE: SOURCE,
}
CONTROLS = (
    ("actual_cost", "ignore_fresh_host_call_cost",
     "turns:1,cuts:1,host:consult::fresh(p,e.before.state),router:routed(p,e.before.state)",
     "turns:1,cuts:1,host:0,router:routed(p,e.before.state)"),
    ("actual_cost", "give_every_notice_its_retained_credit",
     "notices:1, retained:work::bit(b)", "notices:1, retained:1"),
    ("actual_cost", "omit_reserved_history_write",
     "writes:work::bit(w.appended)", "writes:0"),
)


def once(source, anchor, replacement):
    if source.count(anchor) != 1:
        raise ValueError(f"changed predecessor anchor: {anchor}")
    return source.replace(anchor, replacement)


def trace_contract(source):
    # All alterations are Verus specifications or proof declarations.
    # The original executable bodies are copied byte-for-byte.
    source = once(source, "    fn classify(",
                  "    spec fn calls(&self) -> nat;\n\n    fn classify(")
    source = once(source,
                  "ensures controller::typed_route(fixed,public::modeled(rows@),own,Some(selected),cut);",
                  "ensures controller::typed_route(fixed,public::modeled(rows@),own,Some(selected),cut),\n"
                  "            final(self).calls()==old(self).calls()+1;")
    source = once(source,
                  "    pub closed spec fn funded(&self) -> bool { self.public.valid() }",
                  "    pub closed spec fn funded(&self) -> bool { self.public.valid() }\n"
                  "    pub proof fn storage_bound(&self)\n"
                  "        requires self.funded(),\n"
                  "        ensures self.projection().len()+self.fuel()<=self.capacity(),\n"
                  "    { self.public.model_length(); }")
    source = once(source, "            &&& !(charge.request && charge.response)\n",
                  "            &&& !(charge.request && charge.response)\n"
                  "            &&& charge.own==(selected.unwrap().2 is Original)\n"
                  "            &&& (charge.request || charge.response || charge.attempt ==> charge.own)\n"
                  "            &&& final(router).calls()==old(router).calls()+if selected.unwrap().2 is Original {1nat} else {0nat}\n")
    source = once(source, "            &&& out.is_some()==selected.is_some()\n",
                  "            &&& out.is_some()==selected.is_some()\n"
                  "            &&& final(router).calls()==old(router).calls()+if selected matches Some((_,_,journal::Choice::Original(_))) {1nat} else {0nat}\n")
    return once(source, "                    &&& n.attempts.len()==s.attempts.len()+work::bit(w.attempt)\n",
                "                    &&& n.attempts.len()==s.attempts.len()+work::bit(w.attempt)\n"
                "                    &&& !(w.request && w.response)\n"
                "                    &&& w.own==(selected.unwrap().2 is Original)\n"
                "                    &&& (w.request || w.response || w.attempt ==> w.own)\n"
                "                    &&& j@.len()==prior.len()+work::bit(w.request)+work::bit(w.appended)\n")

def check(work, boundary, roster, focus, focus_module):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("response_choice_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("response_choice_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    pins = {}
    exports = None

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting verified input: {name}")

    for folder, digest in PARENTS.items():
        receipt = PROOF / folder / "evidence.json"
        if sha(receipt) != digest:
            raise ValueError(f"changed verified predecessor receipt: {folder}")
        previous = json.loads(receipt.read_bytes())
        if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
            raise ValueError(f"unexpected predecessor toolchain: {folder}")
        if exports is None:
            exports = previous["exports_sha256"]
        elif exports != previous["exports_sha256"]:
            raise ValueError("predecessors used different exports")
        for name, hash_value in previous["inputs_sha256"].items():
            pin(name, hash_value)
        pin(str(receipt.relative_to(ROOT)), digest)
    for path in (HERE / "check.py", SOURCE):
        pin(str(path.relative_to(ROOT)), sha(path))

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof dependency: {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed proof export: {name}")

    authenticate()
    with native.checkout_reads() as reads:
        lib, staged = runpy.run_path(str(REQUEST))["stage"](work, native)
    for path in {REQUEST, RANK, REJECT, *MODULES.values(), *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    target = lib.with_name(MODULE + ".rs")
    with lib.open("a") as out:
        for name, source in MODULES.items():
            destination = lib.with_name(name + ".rs")
            if name == "serial_work":
                code = source.read_text()
                for lemma in ("raw_reconcile", "notice_raw", "selection_raw"):
                    anchor = f"\nproof fn {lemma}("
                    if code.count(anchor) != 1:
                        raise ValueError(f"changed original private reconciliation lemma: {lemma}")
                    code = code.replace(anchor, f"\npub proof fn {lemma}(")
                destination.write_text(code)
            elif name == "reserved_history":
                marker = "    pub open spec fn valid(&self) -> bool"
                declaration = (
                    "    pub proof fn model_length(&self)\n"
                    "        requires self.valid(),\n"
                    "        ensures self.model().len()==self.length(),\n"
                    "    {\n"
                    "        assert(self.storage@.take(self.used as int).len()==self.used);\n"
                    "    }\n\n"
                )
                destination.write_text(once(source.read_text(), marker, declaration + marker))
            elif name == "reserved_serial_controller":
                destination.write_text(trace_contract(source.read_text()))
            else:
                shutil.copyfile(source, destination)
            out.write(f"pub mod {name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "5"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", focus_module,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", MODULE, "--verify-function", function, lib],
               work, target, label, function, old, new)
        for function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    parser.add_argument("--focus-module", choices=(MODULE, "reserved_serial_controller", "reserved_history"), default=MODULE)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-integrated-run-cost-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.focus_module)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
