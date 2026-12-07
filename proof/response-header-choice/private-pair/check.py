"""Bind the returned native bodies and addressed header bytes to the verified stock ballot."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sequence(hex_bytes):
    return "seq![" + ",".join(str(b) + "u8" for b in bytes.fromhex(hex_bytes)) + "]"


def check():
    native_path = HERE / "native-evidence.json"
    native = json.loads(native_path.read_bytes())
    menu_path = HERE / "menu.json"
    menu = json.loads(menu_path.read_bytes())
    if native["checker_sha256"] != digest(HERE / "local.py") or native["fixture_sha256"] != digest(HERE / "trial.rs.in"):
        raise ValueError("different native experiment")
    if native["menu_sha256"] != digest(menu_path):
        raise ValueError("different private menu")
    stock_path = HERE.parent / "evidence.json"
    stock = json.loads(stock_path.read_bytes())
    root = ROOT / "proof/response-header-choice/choice.rs"
    inputs = [root, HERE / "ballot.rs.in", Path(__file__), native_path, menu_path, stock_path]
    for name, expected in stock["source_sha256"].items():
        if digest(ROOT / name) != expected:
            raise ValueError(name)
    def project(rows, prompts, targets):
        template = (HERE / "ballot.rs.in").read_text()
        for bit, prefix in enumerate(("LOW","HIGH")):
            row = rows[bit]
            if row["choice"] != bit or row["prompt_hex"] != prompts[bit]:
                raise ValueError("different private arm")
            template = template.replace(prefix + "_BODY", sequence(row["body_hex"]))
            template = template.replace(prefix + "_HEADER", sequence(row["header_hex"]))
            template = template.replace(prefix + "_TARGET", str(targets[bit]) + "u32")
        return template

    modules = {"ballot": project(native["rows"], menu["prompts_hex"], menu["body_targets"])}
    if native["matched_count_confirmation"]:
        left = native["rows"][0]
        candidate = next(row for row in native["screen"] if row["worker_polls"] == left["worker_polls"]
                         and row["header_hex"] != left["header_hex"])
        prompts = [left["prompt_hex"],candidate["prompt_hex"]]
        targets = [menu["body_targets"][0], len(bytes.fromhex(candidate["body_hex"]))]
        modules["matched_ballot"] = project(native["matched_count_confirmation"],prompts,targets)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    for name, expected in stock["tools_sha256"].items():
        if digest(verus.parent / name) != expected:
            raise ValueError(name)
    rustc = Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if digest(rustc) != stock["rustc_sha256"]:
        raise ValueError("different compiler")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("tee/boundary/src/finite_oracle.rs","tee/boundary/src/offer.rs"):
            dst = work / name
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT / name, dst)
        staged = work / root.relative_to(ROOT)
        staged.parent.mkdir(parents=True)
        staged.write_text(root.read_text() + "".join(f"\nmod {name};\n" for name in modules))
        for name, template in modules.items():
            staged.with_name(name + ".rs").write_text(template)
        flags = [verus,"--crate-name","private_pair","--crate-type","lib","--num-threads","1",
                 "--triggers-mode","silent","--out-dir",work]
        run = subprocess.run([*flags,"--no-cheating","--compile",staged], text=True, capture_output=True)
        count = re.search(r'verification results:: (\d+) verified, 0 errors',run.stdout)
        if run.returncode or not count or "partial verification" in run.stdout:
            raise ValueError(run.stdout + run.stderr)
        # Leave the observed source body/header unchanged while changing its nominated socket.
        for name, template in modules.items():
            old = "Menu { address: 0usize"
            if template.count(old) != 1:
                raise ValueError("ambiguous ballot control")
            module = staged.with_name(name + ".rs")
            module.write_text(template.replace(old,"Menu { address: 1usize"))
            bad = subprocess.run([*flags,"--verify-only-module",name,"--verify-function","measured",staged],
                                 text=True,capture_output=True)
            if bad.returncode != 1 or "assertion failed" not in bad.stderr or "verified, 1 errors" not in bad.stdout:
                raise ValueError(bad.stdout + bad.stderr)
            module.write_text(template)
        return {"schema":"same-socket-private-menu-source-ballot/v1", "strict_verified_bodies":int(count[1]),
                "rejected_control":"nominate_a_different_socket", "confirmed_source_laws":{name:{"qualified_mass":2,"total_mass":2} for name in modules},
                "ideal_exception_mass_measured":False, "source_sha256":{str(p.relative_to(ROOT)):digest(p) for p in inputs}}


if __name__ == "__main__":
    print(json.dumps(check(),sort_keys=True,indent=2))
