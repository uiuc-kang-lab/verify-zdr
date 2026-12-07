#!/usr/bin/env python3
"""Check private receipt delivery and the admitted public responder in one application crate.

The private return names the account and body accepted at installation. The public
call retains its admission, offer and responder hypotheses. A whole-run result
also needs a joint scheduler and a separate computational probability bound.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import check_private_ideal_port as private
import check_selected_preparation as public

HERE = Path(__file__).resolve().parent
ROOT = public.tools.joined.ROOT
PUBLIC = public.HERE / "selected-preparation-evidence.json"
PRIVATE = Path(private.__file__).resolve().with_name("private-ideal-port-evidence.json")
PUBLIC_PIN = "bae57a3e3881887a73c024800387f22da5ec01d25cf8ab8d0440433f0c370ec0"
PRIVATE_PIN = "d806c53f72267db138967b5dc9a7972be850e647e345a999c9fcda1be0a4fdf3"
MANIFEST = HERE / "joined-private-dependencies.json"
MANIFEST_PIN = "6928d514d624b09a71364faf8f6f1c84c06753ea9948ede32991550b37027e55"
LEGACY = ("ideal_port_boundary", "application_scheduler", "joint_environment", "joint_port_delivery")
JOIN = ("owned_application", public.joined.link.CRATE, public.terms.CRATE)
sha = public.tools.base.sha


def predecessors():
    receipt = public.model.parent.parent.parent.parent.cut.receipt
    left = receipt(PUBLIC, PUBLIC_PIN)
    right = receipt(PRIVATE, PRIVATE_PIN)
    if right["rustc_sha256"] != left["rustc_sha256"] or right["tools_sha256"] != left["tools_sha256"]:
        raise ValueError("different qualification toolchains")
    return left, right


def inputs(nodes):
    return {name: list(deps) for name, (_, deps) in nodes.items()}


def stage(work, left, right):
    gate_work, port_work = work / "admission", work / "private"
    gate_work.mkdir()
    port_work.mkdir()
    prior, gate = public.stage(gate_work)
    if (public.expected(prior) != left["verified"] or public.digests(gate_work, gate) != left["verified_trees_sha256"]
            or inputs(gate) != left["dependency_closure"]):
        raise ValueError("different qualified responder application")
    _, port, counts = private.assemble(port_work)
    if (counts != right["verified"] or private.snapshot(port) != right["joined_source_sha256"]
            or inputs(port) != right["dependency_closure"]):
        raise ValueError("different qualified private delivery application")
    root, deps = gate[JOIN[0]]
    merged = {n: value for n, value in gate.items() if n not in JOIN}
    merged.update({n: port[n] for n in LEGACY})
    merged[JOIN[0]] = (private.stage.application(root, work / "combined"), (*deps, *LEGACY))
    for name in JOIN[1:]:
        src, deps = gate[name]
        merged[name] = (src, (*deps, *LEGACY))
    return merged


def counts(left, right):
    answer = {**left["verified"], **{n: right["verified"][n] for n in LEGACY}}
    old = json.loads(private.PRIOR.read_bytes())
    answer[JOIN[0]] += right["verified"][private.stage.APP] - old["verified"][JOIN[0]]
    return answer


def sources(left, right, nodes):
    old_layout = {name: (nodes[name][0], deps) for name, deps in left["dependency_closure"].items()}
    trees = public.digests(nodes["client_stream"][0].parent, old_layout)
    if any(trees[n] != digest for n, digest in left["verified_trees_sha256"].items() if n != JOIN[0]):
        raise ValueError("a public source outside the combined application changed")
    # The legacy receipt identifies individual Rust inputs, including included source files.
    legacy = private.snapshot({n: nodes[n] for n in LEGACY})
    if legacy != {n: right["joined_source_sha256"][n] for n in LEGACY}:
        raise ValueError("different private source inputs")
    return trees, legacy


def cache(work, nodes, gate_exports, port_exports):
    target = work / "exports"
    target.mkdir()
    if sha(MANIFEST) != MANIFEST_PIN:
        raise ValueError("different predecessor binary manifest")
    expected = json.loads(MANIFEST.read_bytes())
    names = {n for n in nodes if n not in JOIN}
    files = {f for n in names for f in (n + ".vir", "lib" + n + ".rlib")}
    if set(expected) != files:
        raise ValueError("wrong cached dependency closure")
    for n in sorted(names):
        source = port_exports if n in LEGACY else gate_exports
        for file in (n + ".vir", "lib" + n + ".rlib"):
            dest = target / file
            shutil.copyfile(source / file, dest)
            if sha(dest) != expected[file]:
                raise ValueError("unqualified cached dependency " + file)


def rebuild(work, nodes, want, verus):
    exports = work / "exports"
    for name in JOIN:
        root, deps = nodes[name]
        flags = public.tools.returned.parent.tools.verify_flags(verus, exports, name, deps)
        count = public.tools.base.strict([*flags, "--no-cheating", "--compile", "--export", exports / (name + ".vir"), root], work)
        if count != want[name]:
            raise ValueError("different full proof count for " + name)


def ordinary(work, nodes, expected_packages):
    cargo = work / "cargo"
    cargo.mkdir()
    packages = [n for n in nodes if n != "tokenizer_std_specs"]
    for name in packages:
        root, deps = nodes[name]
        pkg = cargo / name
        pkg.mkdir()
        text = (f'[package]\nname={json.dumps(name)}\nversion="0.1.0"\nedition="2021"\n'
                f'[lib]\npath={json.dumps(str(root))}\n[dependencies]\n'
                f'vstd={{path={json.dumps(str(ROOT / ".tools/verus-source/source/vstd"))}}}\n')
        text += "".join(f'{d}={{path="../{d}"}}\n' for d in deps if d != "tokenizer_std_specs")
        if name == "confined_inference":
            text += '[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        (pkg / "Cargo.toml").write_text(text)
    (cargo / "Cargo.toml").write_text('[workspace]\nresolver="2"\nmembers=' + json.dumps(packages) + '\n')
    shutil.copyfile(ROOT / "tee/Cargo.lock", cargo / "Cargo.lock")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True, stdout=subprocess.DEVNULL)
    selected = [list(pkg) for pkg in sorted(private.registry(cargo / "Cargo.lock"))]
    if selected != expected_packages:
        raise ValueError("different compiler packages")
    # The last executable crate compiles the shared application and its four private imports.
    # The following issued-terms crate is a proof-only Verus article.
    process = subprocess.run(["cargo", "check", "--quiet", "--release", "--offline", "--locked", "-p", JOIN[1]],
                             cwd=cargo, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if process.returncode:
        raise ValueError(process.stdout)
    return selected


def controls(work, nodes, verus):
    root, deps = nodes[JOIN[0]]
    controls = []
    for name, crate, filename, module, method, old, new in public.admission.CONTROLS:
        if name == "prepare_a_model_on_a_spent_lane":
            controls.append((name, filename, module, method, old, new))
    for name, method, old, new in private.CONTROLS:
        if name == "address_a_different_v2_receipt":
            controls.append((name, private.stage.ARTICLE.name, "borrowed_ideal_receipt", method, old, new))
    if len(controls) != 2:
        raise ValueError("missing joined control")
    flags = public.tools.returned.parent.tools.verify_flags(verus, work / "exports", JOIN[0], deps)
    rejected = []
    for name, filename, module, method, old, new in controls:
        directory = work / name
        shutil.copytree(root.parent, directory)
        target = directory / filename
        target.write_text(private.stage.once(target.read_text(), old, new))
        code, log = public.tools.base.checked([*flags, "--verify-only-module", module,
                                              "--verify-function", method, directory / root.name], directory)
        if (code != 1 or not re.search(r"^error: (assertion failed|(?:pre|post)condition not satisfied)\n\s*--> [^\n]*" + re.escape(filename) + ":", log, re.M)
                or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$", log, re.M)
                or re.search(r"timed? ?out|rlimit|resource limit|panicked|internal error|error\[E", log, re.I)):
            raise ValueError("different joint control " + name + "\n" + log)
        rejected.append(name)
    return sorted(rejected)


def evidence(left, right, nodes, want, packages, rejected):
    trees, legacy = sources(left, right, nodes)
    return {
        "public_receipt_sha256": PUBLIC_PIN, "private_receipt_sha256": PRIVATE_PIN,
        "verified": want, "reverified": {n: want[n] for n in JOIN}, "dependency_closure": inputs(nodes),
        "verified_public_trees_sha256": trees, "verified_private_sources_sha256": legacy,
        "ordinary_cargo_check_registry": packages, "ordinary_cargo_target": JOIN[1], "rejected_changes": rejected,
        "source_sha256": {"proof/shared-responder-v2/" + f.name: sha(f) for f in (Path(__file__), MANIFEST, PUBLIC, PRIVATE)},
        **{k: left[k] for k in ("issued_game_sha256", "issued_terms_article_sha256", "public_checkpoint_sha256", "rustc_sha256", "tools_sha256")},
    }


def replay(work, gate_exports, port_exports):
    left, right = predecessors()
    nodes = stage(work, left, right)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if sha(rustc) != left["rustc_sha256"] or any(sha(verus.parent / name) != digest for name, digest in left["tools_sha256"].items()):
        raise ValueError("different verifier, solver or compiler")
    want = counts(left, right)
    if gate_exports is None:
        public.tools.returned.verify(work, nodes, verus, want)
    else:
        cache(work, nodes, gate_exports, port_exports)
        rebuild(work, nodes, want, verus)
    original = sources(left, right, nodes)
    rejected = controls(work, nodes, verus)
    packages = ordinary(work, nodes, right["ordinary_cargo_check_registry"])
    if original != sources(left, right, nodes):
        raise ValueError("source changed during checks")
    return evidence(left, right, nodes, want, packages, rejected)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--public-exports", type=Path)
    cli.add_argument("--private-exports", type=Path)
    cli.add_argument("--work", type=Path)
    args = cli.parse_args()
    if bool(args.public_exports) != bool(args.private_exports):
        cli.error("supply both export directories to authenticate a cached closure")
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.public_exports, args.private_exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.public_exports, args.private_exports)
    print(json.dumps(result, indent=2, sort_keys=True))
