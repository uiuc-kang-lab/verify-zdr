"""Exercise preinstalled duplicate rank tickets on two independent selected-Qwen/Snow dispatchers."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import local

HERE = Path(__file__).resolve().parent
PARENT = HERE / "local-evidence.json"
PARENT_SHA = "eaee0c81b380476da7d6b780a299e5fcf6195e05e1cc192b1514d450e1b9ae1b"
MODULE_PINS = {
    "weighted": "0ff437b64fc8b3518894ba641e3834dae8380938b677874171eac691534a12d1",
    "round_law": "7d19012fc6e00c0e2822f3c198dbf3f8efa8e412f04d4cef909d59d5ce5cdff4",
}
SOURCE = HERE / "weighted_local.rs.in"
ADAPTIVE = HERE / "weighted_adaptive.rs.in"
MARK = "Weighted one-token rounds completed on separately addressed selected Qwen sessions"
EXPECTED = [
    "words=[1, 0] ranks=[5, 0] withheld_per_arm=2 stock_socket=0 stock_status=published "
    "stock_header=[0, 0, 0, 31] poll_socket=1 cancelled_private_status=2 frames_per_arm=2 receipts_per_arm=2 private_records_per_arm=2",
    "words=[2, 0] ranks=[5, 0] withheld_per_arm=2 stock_socket=0 stock_status=silent "
    "stock_header=[] poll_socket=1 cancelled_private_status=2 frames_per_arm=1 receipts_per_arm=1 private_records_per_arm=1",
    "adaptive words=[1, 0] quiet=false:false real_commands=[Some(0), Some(1), None] committed_commands=[Some(0), Some(1), None] "
    "real_widths=[4, 4] committed_widths=[4, 4] real_private=[(1, 0)] committed_private=[(1, 0)]",
    "adaptive words=[1, 0] quiet=true:true real_commands=[Some(0), None] committed_commands=[Some(0), None] "
    "real_widths=[0] committed_widths=[0] real_private=[] committed_private=[]",
    "adaptive words=[1, 0] quiet=true:false real_commands=[Some(0), None] committed_commands=[Some(0), Some(1), None] "
    "real_widths=[0] committed_widths=[4, 4] real_private=[] committed_private=[(1, 0)]",
    MARK,
]
sha = local.profiled.sha


def add_schedules(text, mode, edit):
    signature, body = text.split(") -> Transcript {\n")
    if not signature.startswith("pub(super) fn run("):
        raise ValueError("different inherited arm entry point")
    # Both schedules enter the same setup, owning fresh sessions on every call.
    inner = signature.replace("pub(super) fn run(", "fn execute(adaptive: bool, ")
    body = edit(body, "        use response_token_budget::header_test::accepts;", f"""
        if adaptive {{
            let trace = adaptive_endpoint!({mode},app,journal,deadlines,support,rank_policy,words,audit,sinks);
            return TrialTranscript::Adaptive(trace);
        }}
        use response_token_budget::header_test::accepts;""")
    body = edit(body, "Transcript{turns,flights,requests", "TrialTranscript::Fixed(Transcript{turns,flights,requests")
    body = edit(body, "seals:a.seals.clone(),records}", "seals:a.seals.clone(),records})")
    staged = inner + ") -> TrialTranscript {\n" + body
    for entry, output, variant, enabled in [
        ("run", "Transcript", "Fixed", "false"),
        ("adaptive_run", "AdaptiveTrace", "Adaptive", "true"),
    ]:
        wrapper = signature.replace("fn run(", f"fn {entry}(").replace("mut d: Deployment", "d: Deployment")
        staged += wrapper + f""") -> {output} {{
    match execute({enabled}, quiet, words, support, rank_policy, weights, public, d) {{
        TrialTranscript::{variant}(result) => result,
        _ => unreachable!("unexpected trial schedule"),
    }}
}}
"""
    return staged


def stage(work, weights):
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("different predecessor policy replay")
    prior = json.loads(PARENT.read_bytes())
    if any(sha(HERE / name) != pin for name, pin in prior["source_sha256"].items()):
        raise ValueError("different predecessor model fixture or budget module")
    cargo, enrolled = local.fixture(work, weights)
    local.attach(cargo)
    if any(sha(cargo / name) != pin for name, pin in prior["generated_sha256"].items()):
        raise ValueError("different two-seat fixture")
    package = cargo / "response_token_budget"
    for module, expected in MODULE_PINS.items():
        source = HERE / f"{module}.rs"
        if sha(source) != expected:
            raise ValueError(f"different qualified {module} source")
        shutil.copyfile(source, package / source.name)
    with (package / "lib.rs").open("a") as stream:
        stream.write("".join(f"pub mod {module};\n" for module in MODULE_PINS))
    shutil.copyfile(SOURCE, cargo / "profiled_sessions.rs")
    shutil.copyfile(ADAPTIVE, cargo / "weighted_adaptive.rs")

    edit = local.profiled.vectors.checked_once
    for mode in ("real", "comparison"):
        path = cargo / f"profiled_{mode}_arm.rs"
        text = edit(path.read_text(), "support: &Support,", "support: &Support, rank_policy: &Policy,")
        text = edit(text, "let mut accepted = [false; 2];", "let mut turns=Vec::new();\n        let mut accepted = [false; 2];")
        text = edit(text, "Some(s),words,support);", "Some(s),words,support,rank_policy);")
        text = edit(text, "assert!(!accepts(&empty,EXPECTED_BODY));", """assert!(!accepts(&empty,EXPECTED_BODY));
            turns.push((s,false,Some(s),"withheld",empty,delivered));""")
        text = edit(text, "if s==0 {Some(1)} else {None},words,support);",
                    "if s==0 {Some(1)} else {None},words,support,rank_policy);")
        text = edit(text, "assert_eq!(delivered,s==0);", """assert_eq!(delivered,s==0);
            let status=match result {
                Some(ResultKind::Published)=>"published",Some(ResultKind::Silent)=>"silent",
                _=>panic!("unexpected enabled response result"),
            };
            turns.push((s,true,if s==0 {Some(1)} else {None},status,first.clone(),delivered));""")
        text = edit(text, "Transcript{flights,requests", "Transcript{turns,flights,requests")
        path.write_text(add_schedules(text, mode, edit))
    main = cargo / "main.rs"
    main.write_text(edit(main.read_text(), local.MARK, MARK))
    return cargo, enrolled


def check(work, weights):
    files = [Path(__file__).resolve(), SOURCE, ADAPTIVE, *(HERE / f"{m}.rs" for m in MODULE_PINS)]
    initial = {p.name: sha(p) for p in files}
    cargo, enrolled = stage(work, weights)
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo,
                   stdout=subprocess.DEVNULL, check=True)
    packages = local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if (len(packages), digest) != (enrolled["registry_packages"], enrolled["registry_sha256"]):
        raise ValueError("different Cargo source inventory")
    output = subprocess.check_output(["cargo", "build", "--offline", "--locked", "--release", "--quiet",
        "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    executable, = [r["executable"] for r in map(json.loads, output.splitlines())
                   if r.get("reason") == "compiler-artifact" and r["target"]["name"] == "late-recipient" and r["executable"]]
    lines = subprocess.check_output([executable, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if lines != EXPECTED:
        raise ValueError("different weighted session observations " + repr(lines))
    if initial != {p.name: sha(p) for p in files} or any(
        sha(cargo / "response_token_budget" / f"{m}.rs") != pin for m, pin in MODULE_PINS.items()
    ) or sha(cargo / "weighted_adaptive.rs") != initial[ADAPTIVE.name]:
        raise ValueError("changed weighted replay input")
    return {
        "schema": "selected-one-token-weighted-joint-rounds/v1", "local_policy_evidence_sha256": PARENT_SHA,
        "selected_model_sha256": enrolled["selected_model_sha256"], "arm_trees_sha256": enrolled["arm_trees_sha256"],
        "socket_to_context": enrolled["socket_to_context"], "request_id_hex": enrolled["request_id_hex"],
        "registry_packages": len(packages), "registry_sha256": digest, "cargo_target": "late-recipient",
        "response_cap": 61440, "token_ceiling": 1, "public_rank_tickets": [0,5,5],
        "eligible_ranks": 93, "rank_word_counts": {"0": 21846, "5": 43690},
        "fixed_words_by_socket": [[1,0],[2,0]],
        "adaptive_words_by_socket": [1,0], "adaptive_quiet_by_arm": [[False,False],[True,True],[True,False]],
        "sessions_per_arm": 10, "withheld_calls_per_arm": 4,
        "source_sha256": initial, "executions": lines,
        "generated_sha256": {name: sha(cargo / name) for name in (*local.SOURCES, "weighted_adaptive.rs")},
        "scope": "Each arm runs two fixed schedules and three schedules that use only public read readiness. "
                 "The third readiness schedule supplies different game returns to the two arms. "
                 "Actual framed writes, private recipient status and digests are checked against the same-arm authenticated inputs. "
                 "These are finite local functional cases.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="weighted-selected-") as root:
        evidence = check(Path(root), args.weights.resolve())
    print(json.dumps(evidence, indent=2, sort_keys=True))
