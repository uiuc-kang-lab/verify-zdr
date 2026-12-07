"""Run two private prompt choices from fresh, identically configured offline sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BUDGET = HERE.parents[1] / "response-token-budget"
sys.path.insert(0, str(BUDGET))
import fresh_local as fresh

sha = fresh.base.sha


def check(work, weights):
    menu_path = HERE / "menu.json"
    menu = json.loads(menu_path.read_bytes())
    parent = BUDGET / "fresh_local-evidence.json"
    enrolled = json.loads(parent.read_bytes())
    for name, expected in enrolled["source_sha256"].items():
        if sha(BUDGET / name) != expected:
            raise ValueError("fresh fixture dependency changed: " + name)
    cargo, prior = fresh.base.stage(work, weights)
    package = cargo / "response_token_budget"
    files = [BUDGET / (name + ".rs") for name in fresh.MODULES]
    for path in files:
        shutil.copyfile(path, package / path.name)
    fresh.strengthen(package / "submission.rs")
    if sha(package / "submission.rs") != enrolled["strengthened_submission_sha256"]:
        raise ValueError("submission source changed")
    with (package / "lib.rs").open("a") as stream:
        stream.write("".join(f"pub mod {m};\n" for m in fresh.MODULES))
    with (package / "Cargo.toml").open("a") as stream:
        for name in ("joint_environment", "ideal_port_boundary", "application_scheduler", "client_stream_io"):
            stream.write(f'{name}={{path="../{name}"}}\n')
    main = cargo / "main.rs"
    edit = fresh.base.local.profiled.vectors.checked_once
    code = edit(main.read_text(), "if audit.quiet && c==2 {return None;}", "if audit.quiet && c==1 {return None;}")
    code = edit(code, fresh.base.MARK, fresh.MARK)
    if hashlib.sha256(code.encode()).hexdigest() != enrolled["generated_main_sha256"]:
        raise ValueError("fresh driver entry point changed")
    # Observe the addressed honest bytes that the existing driver frames and consumes.
    replacements = [
        ("struct Observed {", "struct Observed { prefix:Vec<Vec<u8>>,"),
        ("Reply::Context(Cursor::NextResponder(i),Issued::Ready(frame(ch),frame(&e.offer)))",
         "self.audit.borrow_mut().prefix.extend([frame(ch),frame(&e.offer)]);\n                Reply::Context(Cursor::NextResponder(i),Issued::Ready(frame(ch),frame(&e.offer)))"),
        ("let first:[u8;48]=[k,t].concat().try_into().unwrap();",
         "let first:[u8;48]=[k,t].concat().try_into().unwrap();\n                self.audit.borrow_mut().prefix.push(frame(&first));"),
        ("self.audit.borrow_mut().finishes.push((ctx,id));",
         "self.audit.borrow_mut().prefix.push(frame(&[k,t].concat()));\n                self.audit.borrow_mut().finishes.push((ctx,id));"),
        ("let ct=encrypted(audit.clients.get_mut(&(a as usize-1)).unwrap(),&p)?;",
         "assert_eq!(audit.prefix.len(),4);\n                let ct=encrypted(audit.clients.get_mut(&(a as usize-1)).unwrap(),&p)?;"),
        (fresh.MARK, "Completed two private prompt choices"),
    ]
    for old, new in replacements:
        code = edit(code, old, new)
    main.write_text(code)
    shutil.copyfile(HERE / "trial.rs.in", cargo / "deferred_local.rs")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True, stdout=subprocess.DEVNULL)
    inventory = fresh.base.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    registry = hashlib.sha256(json.dumps(sorted(inventory), separators=(",", ":")).encode()).hexdigest()
    if registry != enrolled["registry_sha256"]:
        raise ValueError("different offline dependency inventory")
    artifacts = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet", "--bin",
                                         "late-recipient", "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    executable, = [r["executable"] for r in map(json.loads, artifacts.splitlines()) if r.get("reason") == "compiler-artifact"
                   and r["target"]["name"] == "late-recipient" and r["executable"]]
    lines = subprocess.check_output([executable, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if len(lines) not in (8,10) or lines[-1] != "Completed two private prompt choices":
        raise ValueError(lines)
    if not lines[2].startswith("public_handshake_frames="):
        raise ValueError(lines[2])
    frames = [bytes.fromhex(v) for v in lines[2].split("=")[1].split(",")]

    def observations(label, section, prompts):
        rows = []
        for i, (line, prompt) in enumerate(zip(section, prompts, strict=True)):
            m = re.fullmatch(label + r"=(\d) prompt=([0-9a-f]+) body=([0-9a-f]*) header=([0-9a-f]{8}) polls=(\d+) receipt=36 private=1", line)
            if not m or int(m[1]) != i or m[2] != prompt or len(bytes.fromhex(prompt)) != 5:
                raise ValueError(line)
            if int(m[4],16) != 26 + len(bytes.fromhex(m[3])):
                raise ValueError("wrong returned header")
            rows.append({"choice": i, "prompt_hex": m[2], "body_hex": m[3], "header_hex": m[4], "worker_polls": int(m[5]),
                         "receipt_bytes": 36, "private_completions": 1})
        return rows

    rows = observations("choice",lines[:2],menu["prompts_hex"])
    if [len(bytes.fromhex(r["body_hex"])) for r in rows] != menu["body_targets"]:
        raise ValueError("different private-menu targets")
    screen = observations("screen",lines[3:7],[p.encode().hex() for p in menu["additional_prompt_screen"]])
    left = rows[0]
    found = next((r for r in screen if r["worker_polls"] == left["worker_polls"]
                  and r["header_hex"] != left["header_hex"]),None)
    confirmed = observations("confirmation",lines[7:-1],[left["prompt_hex"],found["prompt_hex"]] if found else [])
    if found:
        for expected, actual in zip([left,found],confirmed):
            if actual["worker_polls"] != expected["worker_polls"] or actual["header_hex"] != expected["header_hex"]:
                raise ValueError("confirmation did not reproduce selected target and count")
    return {"schema": "same-socket-private-response-pair/v1", "model_sha256": prior["selected_model_sha256"],
            "registry_sha256": registry, "fresh_source_evidence_sha256": sha(parent),
            "generated_main_sha256": sha(main), "fixture_sha256": sha(cargo / "deferred_local.rs"),
            "checker_sha256": sha(Path(__file__)), "menu_sha256": sha(menu_path), "rows": rows,
            "screen": screen, "matched_count_confirmation": confirmed,
            "common_pre_request_framed_bytes": [len(v) for v in frames],
            "common_pre_request_framed_sha256": hashlib.sha256(b"".join(frames)).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=fresh.base.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="same-socket-private-") as scratch:
        print(json.dumps(check(Path(scratch), args.weights.resolve()), sort_keys=True, indent=2))
