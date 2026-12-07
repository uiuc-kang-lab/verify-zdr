"""Drive the authenticated two-address fixture with pre-submission public header profiles."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tomllib

import check_handoff_calibration as calibration
import check_response_handoff_sessions as handoff

HERE = Path(__file__).resolve().parent
ROOT = calibration.ROOT
PARENT = Path(handoff.__file__).with_name("response-handoff-sessions.json")
PARENT_SHA = "4aaab3833a562886b553ce83d68a111132dda1f53e9da2198f8e90783a2ebd68"
MARK = "Public header profiles drove the two addressed response handoffs"
INPUTS = ("profiled_response_vectors.py", "profiled_response_steps.rs.in", "profiled_sessions.rs.in")


def add_calibration(cargo, article):
    package = cargo / "handoff_calibration"
    package.mkdir()
    boundary = tomllib.loads((cargo / "owned_application/Cargo.toml").read_text())
    deps = [f'vstd={{path={json.dumps(boundary["dependencies"]["vstd"]["path"])}}}']
    deps.extend(f'{name}={{path="../{name}"}}' for name in calibration.DEPS)
    (package / "Cargo.toml").write_text(
        '[package]\nname="handoff_calibration"\nversion="0.1.0"\nedition="2021"\n'
        + '[lib]\npath=' + json.dumps(str(article.resolve())) + '\n[dependencies]\n'
        + '\n'.join(deps) + '\n')
    manifest = cargo / "Cargo.toml"
    manifest.write_text(manifest.read_text() + 'handoff_calibration={path="handoff_calibration"}\n')


def checked_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("different fixture source near " + before[:70])
    return source.replace(before, after)


def cargo_article(cargo, article):
    # Preserve Rust file-relative module paths and all executable definitions. Two
    # spec-only imports in the Verus presentation do not exist after Cargo erasure.
    root = cargo / "profiled_calibration_source"
    source_dir = root / "proof/noise-packets"
    source_dir.mkdir(parents=True)
    for name in (article.name, "handoff_profile_policy.rs", "handoff_profile_outcome.rs",
                 "response_header_calibration.rs", "header_deadline_profile.rs",
                 "response_deadline_record.rs", "stopped_response_composition.rs"):
        shutil.copyfile(article.with_name(name), source_dir / name)
    boundary_dir = Path("tee/boundary/src")
    (root / boundary_dir).mkdir(parents=True)
    for name in ("finite_oracle.rs", "offer.rs"):
        shutil.copyfile(article.parents[2] / boundary_dir / name, root / boundary_dir / name)
    app = source_dir / article.name
    app.write_text(checked_once(app.read_text(), 'use header_law::{Law, expectation, weight};',
        'use header_law::Law;\n#[cfg(verus_keep_ghost)] use header_law::{expectation, weight};'))
    policy = source_dir / "handoff_profile_policy.rs"
    policy.write_text(checked_once(policy.read_text(),
        'use super::{header_deadline as deadline, offer, response_word, RESPONSE_BODY};',
        'use super::{header_deadline as deadline, offer, RESPONSE_BODY};\n#[cfg(verus_keep_ghost)] use super::response_word;'))
    return app


def native_record(name, digest):
    # Native records name generated files by basename, so authenticate the entire
    # record here; the predecessor native stager separately checks its source set.
    path = PARENT.with_name(name)
    if calibration.sha(path) != digest:
        raise ValueError("different archived native record " + name)
    return json.loads(path.read_bytes())


def public_words():
    # The decision reads only these three previously recorded public lengths.
    # The Rust caller fixes all weights before the new application opens a socket.
    earlier = native_record("causal-response-sessions.json",
        "d910c429189ec5358a16c6cd41d66f6c0b31016fe3bbb5a2656fa6eb3d8948a6")
    archive = native_record("archived-handoff-profile.json",
        "96f3f437084adb85640f16909da3ebab3d6d33ed3f03b7202e4a6158502a7880")
    source = archive["public_projection"]["original"]
    quiet, model = [int.from_bytes(bytes.fromhex(word), "big") for word, _ in source]
    stock = earlier["cases"]["stock_prompt"]["response_frame_bytes"] - 4
    if (stock, quiet, model) != (31, 26, 36):
        raise ValueError("different preavailable public headers")
    return stock, quiet, model


def attach(cargo, article):
    if calibration.sha(PARENT) != PARENT_SHA:
        raise ValueError("different native two-address predecessor")
    prior = json.loads(PARENT.read_bytes())
    for name in ("main.rs", "causal_session_io.rs", "handoff_inbox.rs", "handoff_real_arm.rs",
                 "handoff_comparison_arm.rs", "observed_service_poll.rs", "handoff_sessions.rs.in"):
        path = cargo / name.removesuffix(".in")
        if calibration.sha(path) != prior["source_sha256"][name]:
            raise ValueError("different inherited fixture " + name)
    add_calibration(cargo, cargo_article(cargo, article))

    base = (cargo / "handoff_sessions.rs").read_text()
    common = base[base.index("fn prompt("):base.index("struct PublicConstant ")]
    common += base[base.index("fn local_channels("):base.index("macro_rules! sync {")]
    common += base[base.index("macro_rules! endpoint {"):base.index("pub(super) fn trials(")]
    common = checked_once(common, "response_body: 5,", "response_body: 17,")
    for mode in ("real", "comparison"):
        common = checked_once(common, f'"handoff_{mode}_arm.rs"', f'"profiled_{mode}_arm.rs"')
    (cargo / "profiled_common.rs").write_text(common)
    stock, cancelled, model = public_words()
    reference_words = f"const STOCK: u32 = {stock};\nconst EMPTY: u32 = {cancelled};\nconst MODEL: u32 = {model};\n"
    (cargo / "profiled_sessions.rs").write_text(reference_words + (HERE / "profiled_sessions.rs.in").read_text())

    for mode in ("real", "comparison"):
        old = (cargo / f"handoff_{mode}_arm.rs").read_text()
        source = old[:old.index("        let mut journal = app::response_cut_observer::Journal::new();")]
        source = checked_once(source, "    flow: Flow,", "    case: ProfileCase,")
        source = checked_once(source, ") -> Observations {", ") -> Transcript {\n    let decisions = public_decisions(case);")
        source = checked_once(source, "Observed::default()", "Observed { dummy: true, ..Observed::default() }")
        source = checked_once(source, "        for s in 0..2 {\n            let ctx", "        let mut flights = Vec::new();\n        for s in 0..2 {\n            let ctx")
        source = checked_once(source, "            connect_local(&mut app, s, ctx, &offers[ctx], nonce);",
                              "            flights.push(connect_local(&mut app, s, ctx, &offers[ctx], nonce));")
        source = checked_once(source, "let mut headers = Vec::new();", "let mut requests = Vec::new();")
        source = checked_once(source, "            headers.push(public);\n", "")
        prev = "            assert!(matches!(\n                receive(&mut app, Place::Server(1 - s), &[header, cipher].concat()),"
        src = "            requests.push([header, cipher].concat());\n            assert!(matches!(\n                receive(&mut app, Place::Server(1 - s), &requests[s]),"
        source = checked_once(source, prev, src)
        prev = """if flow == Flow::ClassOnly {
                Disclosure::ResultClass
            } else {
                Disclosure::Cancellation
            }"""
        source = checked_once(source, prev, "Disclosure::ResultClass")
        steps = (HERE / "profiled_response_steps.rs.in").read_text()
        source += steps.replace("MODE", mode).replace("COMPARISON", str(mode == "comparison").lower())
        (cargo / f"profiled_{mode}_arm.rs").write_text(source)

    main = cargo / "main.rs"
    source = checked_once(main.read_text(), "    response_calls:Vec<(usize,usize)>,",
        "    response_calls:Vec<(usize,usize)>,\n    response_rows:Vec<(usize,Vec<u8>,Vec<u8>)>,")
    source = checked_once(source, "                Reply::Response(0,Rc::new(ct.clone()),frame(&ct))",
        "                audit.response_rows.push((c as usize-1,m.to_vec(),ct.clone()));\n                Reply::Response(0,Rc::new(ct.clone()),frame(&ct))")
    source = checked_once(source, 'mod handoff {use super::*; include!("handoff_sessions.rs");}',
        'mod profiled {use super::*; include!("profiled_sessions.rs");}')
    source = checked_once(source, "    handoff::trials(&bytes, &model, d);", "    profiled::trials(&bytes, &model, d);")
    main.write_text(checked_once(source, handoff.MARK, MARK))


def execute(cargo, weights, prior):
    if calibration.sha(weights) != prior["selected_model_sha256"]:
        raise ValueError("different selected Qwen model")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    registry = handoff.previous.matched.selected.registry(cargo / "Cargo.lock")
    fingerprint = hashlib.sha256(json.dumps(sorted(registry), separators=(",", ":")).encode()).hexdigest()
    if (len(registry), fingerprint) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different fixture packages")
    build = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
        "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    executable, = [r["executable"] for r in map(json.loads, build.splitlines())
        if r.get("reason") == "compiler-artifact" and r["target"]["name"] == "late-recipient" and r["executable"]]
    lines = subprocess.check_output([executable, weights], cwd=cargo, timeout=600, text=True).splitlines()
    if lines != [
        "matching selected=Some(5),0 rows=2,2 private=2,2 header=31,Some(31) cancelled=26 cross_private=true,true",
        "different selected=Some(10),0 rows=2,2 private=2,2 header=31,Some(36) cancelled=26 cross_private=true,true",
        "absent selected=None,0 rows=2,1 private=2,1 header=31,None cancelled=26 cross_private=true,true",
        "one_ticket_each=3 first_three=3,2 full_header_31=3,1", MARK]:
        raise ValueError("different profiled return evidence " + repr(lines))
    return lines
