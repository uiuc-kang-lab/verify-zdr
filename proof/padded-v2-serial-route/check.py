"""Verify the lazy router within the original fixed-storage serial controller."""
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
MODULE = "serial_route"
SOURCE = HERE / "route.rs"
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
    ("original", "run_response_classifier_before_the_request",
     "if let Some(i) = self.backend.request(rows,signal,action) {",
     "if let Some(i) = self.backend.response(rows,signal,action) {"),
    ("original", "redesignate_an_already_marked_launch",
     "if !started && (slot.marked_honest || slot.marked_corrupt) {", "if false {"),
    ("original", "drop_the_reached_fallback_offer",
     "let offer = self.backend.fallback(rows,signal,action,slot,Ghost(own));",
     "let offer = dispatch::Offer::Other;"),
)


def replace(code, old, new, label, count=1):
    if code.count(old) != count:
        raise ValueError(f"changed staged controller anchor: {label}")
    return code.replace(old, new)


def seat_accessor(code):
    old = "    pub closed spec fn own_cache(&self) -> dispatch::Slot { self.dispatch }"
    return replace(code, old, old + """
    pub fn retained_own_cache(&self) -> (slot:dispatch::Slot)
        ensures slot == self.own_cache(),
    { self.dispatch }
""", "retained serial own cache")


def ready_router(code):
    old = "pub trait Router<'a,T:public::ApplicationRow,A:RuntimeAction,G> {"
    code = replace(code, old, old + """
    spec fn ready(&self, fixed:controller::Installed<G>, own:Seq<send::Move>,
        view:raw::Public, signal:joint::Bytes, choice:journal::Choice) -> bool;
    spec fn meter(&self) -> crate::serial_route::Calls;
    spec fn branch_charge(&self, slot:dispatch::Slot, view:raw::Public,
        signal:joint::Bytes, choice:journal::Choice) -> crate::serial_route::Calls;
""", "reached router qualification")
    old = "        &mut self, rows:&[public::Row<'a,T>], signal:&[u8], action:&A,"
    code = replace(code, old, old + " slot:dispatch::Slot,", "runtime own summary")
    old = "        requires action.choice()==selected.2, selected.2 is Original, signal@==selected.1,"
    code = replace(code, old, old + """
            dispatch::represents(slot,own),
            old(self).ready(fixed,own,public::modeled(rows@),signal@,selected.2),
""", "original own summary and installed readiness")
    old = "        ensures controller::typed_route(fixed,public::modeled(rows@),own,Some(selected),cut);"
    code = replace(code, old, old[:-1] + """,
            final(self).meter() == crate::serial_route::plus(old(self).meter(),
                old(self).branch_charge(slot,public::modeled(rows@),signal@,selected.2));
""", "charge each selected router branch")
    old = "            &&& allowed_launch(old(self).own_cache(),selected)"
    code = replace(code, old, old + """
            &&& ((selected.is_some() && selected.unwrap().2 is Original)
                ==> old(router).ready(fixed,s.own,request::projected(prior),signal@,selected.unwrap().2))
""", "reachable ordinary router readiness", 2)
    old = "            &&& final(self).capacity()==old(self).capacity()"
    code = replace(code, old, old + """
            &&& final(router).meter() == crate::serial_route::plus(old(router).meter(),
                if selected.is_some() && selected.unwrap().2 is Original {
                    old(router).branch_charge(old(self).own_cache(),request::projected(prior),signal@,selected.unwrap().2)
                } else { crate::serial_route::zero() })
""", "integrated router meters on the same selected cut", 2)
    old = "router.classify(self.public.view(),signal,action,Ghost(fixed),Ghost(s.own),Ghost(original.unwrap()))"
    return replace(code, old,
        "router.classify(self.public.view(),signal,action,self.seat.retained_own_cache(),"
        "Ghost(fixed),Ghost(s.own),Ghost(original.unwrap()))", "use retained original own summary")



def check(work, boundary, roster, focus, focus_module=MODULE):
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
            elif name == "serial_controller":
                destination.write_text(seat_accessor(source.read_text()))
            elif name == "reserved_serial_controller":
                destination.write_text(ready_router(source.read_text()))
            else:
                shutil.copyfile(source, destination)
            out.write(f"pub mod {name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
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
    parser.add_argument("--focus-module", choices=(MODULE, "reserved_serial_controller"), default=MODULE)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-route-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.focus_module)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
