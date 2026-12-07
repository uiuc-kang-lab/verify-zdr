"""Qualify the successful renderer projection and the public response-size decision."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODEL = ROOT / "proof/model-decoder"
NATIVE = MODEL / "text-decode-evidence.json"
PINS = ROOT / "proof/response-header-choice/evidence.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    native = json.loads(NATIVE.read_bytes())
    if sha(NATIVE) != "cbc45a410a60c3401a01377bfe35fc17a9f7c969ac5fcc5af86f9d356eacb61e":
        raise ValueError("different decoder machine qualification")
    machine = native["common_machine_results"]["proofs"]
    checks = [f"append_{n}_bytes.exact_copied_bytes" for n in range(7)] + [
        "skip_special.published","finish_full_clean.publication","finish_room_clean.publication",
        "finish_replacement.publication","finish_replacement.suffix_zero","byte_advance.new_count","byte_return.new_count"]
    if any(machine[c]!="unsat" for c in checks):
        raise ValueError("missing native store or increment judgment")
    src = work / "src"
    src.mkdir(parents=True)
    inputs = [*sorted((ROOT/"src").glob("tokenizer*.rs")),*sorted((ROOT/"models/tokenizer").glob("*")),
              ROOT/"proof/stdlib/src/lib.rs", ROOT/"scripts/verify-stdlib.sh",MODEL/"text_decode_folds.rs",
              MODEL/"text_decode_driver.py",MODEL/"text_token_append.py",MODEL/"text_token_table.py"]
    for path in inputs:
        name = str(path.relative_to(ROOT))
        if sha(path)!=native["verification_inputs"][name]:
            raise ValueError(name)
    for path in (ROOT/"src").glob("tokenizer*.rs"):
        shutil.copyfile(path,src/path.name)
    shutil.copytree(ROOT/"models/tokenizer",work/"models/tokenizer")
    shutil.copyfile(MODEL/"text_decode_folds.rs",src/"text_decode_folds.rs")
    shutil.copyfile(ROOT/"proof/shared-responder-v2/causal_sizing.rs",src/"causal_sizing.rs")
    for name in ("decision","renderer"):
        shutil.copyfile(HERE/(name+".rs"),src/(name+".rs"))
    root=src/"lib.rs"
    root.write_text("mod tokenizer;\nmod causal_sizing;\nmod decision;\n"
                    "#[cfg(verus_keep_ghost)] mod text_decode_folds;\n#[cfg(verus_keep_ghost)] mod renderer;\n")
    return root,checks


def verify(work, focus=None):
    root,checks=stage(work)
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    pins=json.loads(PINS.read_bytes())
    for name,expected in pins["tools_sha256"].items():
        if sha(verus.parent/name)!=expected:raise ValueError(name)
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if sha(rustc)!=pins["rustc_sha256"]:raise ValueError("different rustc")
    env={**os.environ,"RUST_MIN_STACK":"67108864"}
    exports=work/"exports"
    subprocess.run(["bash",ROOT/"scripts/verify-stdlib.sh",exports],check=True,env=env,capture_output=True)
    flags=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
           "--import",f"tokenizer_std_specs={exports/'std.vir'}","--extern",
           f"tokenizer_std_specs={exports/'libtokenizer_std_specs.rlib'}","--out-dir",work]
    def run(extra):
        return subprocess.run([*flags,*extra,root],cwd=work,text=True,capture_output=True,env=env,timeout=360)
    good=run(["--verify-only-module",focus] if focus else ["--no-cheating","--compile"])
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count or (focus is None and "partial verification" in good.stdout):
        raise ValueError(good.stdout+good.stderr)
    if focus: return {"focused":focus,"verified":int(count[1])}
    controls=[
        ("decision","Policy::choose","let width=w[i];","let width=1u8;","count_halfwords_as_one_byte"),
        ("decision","Policy::choose","*s!=socket || *id!=self.invocation","*s!=socket","use_a_previous_render_invocation"),
        ("renderer","licensed","earlier+seq![2u8,1u8]","earlier+seq![1u8,1u8]","lose_a_replacement_byte"),
    ]
    for module,method,old,new,label in controls:
        source=root.with_name(module+".rs")
        text=source.read_text()
        if text.count(old)!=1:raise ValueError(label)
        source.write_text(text.replace(old,new))
        result=run(["--verify-only-module",module,"--verify-function",method])
        if result.returncode!=1 or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors',result.stdout) or not re.search(r'(assertion failed|postcondition not satisfied|invariant not satisfied)',result.stderr):
            raise ValueError(label+"\n"+result.stdout+result.stderr)
        source.write_text(text)
    sources=[Path(__file__),HERE/"renderer.rs",HERE/"decision.rs",NATIVE,PINS,ROOT/"proof/shared-responder-v2/causal_sizing.rs"]
    return {"schema":"v2-pre-submission-rendered-response-size/v1","strict_verified_bodies":int(count[1]),
            "native_store_judgments":checks,"source_sha256":{str(s.relative_to(ROOT)):sha(s) for s in sources},
            "rejected_changes":[row[-1] for row in controls],"actual_event_delivery_assessed":False}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="rendered-size-") as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
