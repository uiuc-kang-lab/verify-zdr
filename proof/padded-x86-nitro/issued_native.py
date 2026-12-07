"""Run the verified receiver with the native Snow provider and local binding fixture."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from issued_receiver import HERE, replay

ROOT = HERE.parents[1]
TEE = ROOT / "tee"
FIXTURE = HERE.parent / "approved-issuer-transport/local.rs"
SNOW = TEE / "vendor/snow"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_trait(source, boundary_src, module, trait, impl):
    # Verus rlibs expose ghost trait signatures to ordinary rustc. Fail if a
    # compiled executable ever dispatches one of these proof-only methods.
    raw = (boundary_src / (module + ".rs")).read_text()
    body = raw.split("pub trait " + trait + " {", 1)[1].split("\n}", 1)[0]
    methods = re.findall(r"^    spec (fn .+);$", body, re.M)
    if not methods or source.count(impl) != 1:
        raise ValueError("changed fixture interface: " + impl)
    return source.replace(impl, impl + "\n" + "\n".join(m + ' { unreachable!("ghost dispatch") }' for m in methods))


def registry(lock):
    return {(p["name"],p["version"],p["source"],p["checksum"])
            for p in tomllib.loads(lock.read_text())["package"] if "source" in p}


def native(work, boundary, roster):
    test = work / "native"
    test.mkdir(exist_ok=True)
    tool = Path(os.environ["ZDR_VERUS"]).parent
    original = FIXTURE.read_text().split("fn main() {",1)[0]
    original = original.replace("client, exchange, handshake, issued::Issued,", "client, handshake,")
    source = original + (HERE / "issued_native.rs.in").read_text()
    src = work / "src"
    for module, trait, impl in (
        ("server","Primitives","impl server::Primitives for Issuer {"),
        ("client","Primitives","impl client::Primitives for Fixture {"),
        ("effects","Io","impl confined_boundary::effects::Io for Stream {"),
        ("effects","Io","impl confined_boundary::effects::Io for Receipt {"),
        ("effects","Hash","impl confined_boundary::effects::Hash for Digest {"),
    ):
        source = compile_trait(source,src,module,trait,impl)
    (test/"local.rs").write_text("use vstd::seq::Seq;\nuse confined_boundary::client::Claims;\n" + source)
    noise = (TEE/"src/noise.rs").read_text()
    for trait in ("Secret","Primitives"):
        noise = compile_trait(noise,src,"noise_nk",trait,f"impl noise_nk::{trait} for {trait} {{")
    # Count application AEAD calls separately from the two empty handshake tags.
    for method, argument, guard, counter in (("seal","plain","!plain.is_empty()","APP_SEALS"),
                                             ("open","cipher","cipher.len()>16","APP_OPENS")):
        start = noise.index("    fn " + method + "(&mut self")
        i = noise.index("{",start) + 1
        if argument not in noise[start:i]:
            raise ValueError("changed Snow adapter signature: " + method)
        noise = noise[:i] + f"\n        if {guard} {{ crate::{counter}.fetch_add(1,std::sync::atomic::Ordering::Relaxed); }}" + noise[i:]
    (test/"noise.rs").write_text(noise.replace("use confined_boundary::","use vstd::seq::Seq;\nuse confined_boundary::",1))
    shutil.copy(TEE/"src/memory.rs",test/"memory.rs")
    manifest = f'''[package]
name="issued-receiver-native"
version="0.1.0"
edition="2021"
[[bin]]
name="issued-receiver-native"
path="local.rs"
[dependencies]
zeroize="=1.8.2"
snow={{path={json.dumps(str(SNOW))},default-features=false,features=["default-resolver","use-getrandom","use-chacha20poly1305","use-curve25519","use-sha2"]}}
'''
    (test/"Cargo.toml").write_text(manifest)
    lock = test/"Cargo.lock"
    shutil.copy(TEE/"Cargo.lock",lock)
    subprocess.run(["cargo","metadata","--format-version=1","--offline"],cwd=test,check=True,stdout=subprocess.DEVNULL)
    if not registry(lock) or not registry(lock) <= registry(TEE/"Cargo.lock"):
        raise ValueError("unexpected dependency in native receiver fixture")
    flags = ["cargo","rustc","--release","--offline","--locked","--quiet","--","-A","dead_code","-A","unused_variables"]
    for directory in (tool,roster,boundary,work):
        flags += ["-L",f"dependency={directory}"]
    for name,directory in (("vstd",tool),("confined_boundary",boundary),("response_dispatch",work)):
        flags += ["--extern", f"{name}={directory}/lib{name}.rlib"]
    subprocess.run(flags,cwd=test,check=True)
    binary = test/"target/release/issued-receiver-native"
    result = subprocess.check_output([binary],text=True).strip()
    if result != "refusal and approval checked; crossed into response by 3 bytes; authenticated 61454 padded plaintext bytes; corrupted frame rejected and cleared; checked deferred seal counts and delivery receipt":
        raise ValueError(result)
    inputs = [FIXTURE, HERE/"issued_native.rs.in", Path(__file__), TEE/"src/noise.rs",TEE/"src/memory.rs",
              TEE/"Cargo.lock", SNOW/"Cargo.toml", *sorted((SNOW/"src").rglob("*.rs"))]
    return dict(result=result,fixture_lock_sha256=sha(lock),inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in inputs})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        formal = replay(work)
        receipt = HERE/"issued-receiver-evidence.json"
        if formal != json.loads(receipt.read_text()):
            raise ValueError("native fixture requires the current verified receiver")
        result = native(work,work/"issued/boundary",work/"issued/roster")
        print(json.dumps(dict(**result,formal_receipt_sha256=sha(receipt)),indent=2,sort_keys=True))
