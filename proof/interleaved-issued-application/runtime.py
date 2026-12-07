"""Run new interleavings on the pinned ordinary Noise and honest-peer initialization."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess


def change(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"ambiguous fixture source: {old}")
    return text.replace(old, new)


def run(command, work):
    p = subprocess.run(command, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise ValueError(p.stdout[-6500:])
    return p.stdout


def fixture(root, here, work, imports, verifier, library, load):
    work.mkdir()
    samples = load("sample_adapter", root / "proof/generated-responder-commit/samples.py")
    (work / "noise.rs").write_text(samples.metadata_adapter((root / "tee/src/noise.rs").read_text()))
    shutil.copyfile(root / "tee/src/memory.rs", work / "memory.rs")
    base = (root / "proof/transparent-issued-service/vectors.rs").read_text().split("const NONCE:", 1)[0]
    issuer = (root / "proof/fresh-issuer-responder/vectors.rs").read_text()
    audit = issuer[issuer.index("struct Audit;"):issuer.index("struct Flight(")]
    restricted = issuer[issuer.index("struct Restricted{"):issuer.index("#[derive(Clone)]\nstruct Wire")]
    base = change(base, "// AUDIT_AND_RESTRICTED_ISSUER",
                  audit + "type Log=Rc<RefCell<Vec<(u8,usize,u8)>>>;\n" + restricted)
    parent = (root / "proof/causal-issued-application/vectors.rs").read_text()
    prelude, init = parent.split("fn run(bits:u16,k:usize,mode:Mode) {\n    let owner=19;")
    prelude = change(prelude, "// BASE_TRANSPORT_AND_RESTRICTED_ISSUER", base)
    prelude = change(prelude, "struct Bus {input:", "struct Bus {tap:Option<(usize,Rc<RefCell<Tap>>)>,input:")
    prelude = change(prelude, "n==dst.len()", "if let Some((id,tap))=&b.tap{tap.borrow_mut().read(*id,true,&dst[..n]);}\n        n==dst.len()")
    prelude = change(prelude, "if self.server {b.output.extend_from_slice(bytes);}",
                     "if let Some((id,tap))=&b.tap{tap.borrow_mut().write(*id,!self.server,bytes);}\n        if self.server {b.output.extend_from_slice(bytes);}")
    init = init.split("    {let mut b=bus.borrow_mut();b.short_header=mode", 1)[0]
    init = change(init, "engine(41)", "engine(41+owner as u8)")
    source = prelude + change((here / "vectors.rs").read_text(), "// PARENT_ENROLLMENT", init)
    (work / "main.rs").write_text(source)
    snow = json.dumps(str(root / "tee/vendor/snow"))
    (work / "Cargo.toml").write_text(f"""[package]
name="interleaved-issued-vectors"
version="0.1.0"
edition="2021"
[[bin]]
name="interleaved-issued-vectors"
path="main.rs"
[dependencies]
snow={{path={snow},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"]}}
zeroize="=1.8.2"
""")
    shutil.copyfile(root / "tee/Cargo.lock", work / "Cargo.lock")
    run(["cargo", "metadata", "--offline", "--format-version=1"], work)
    registry = samples.registry(work / "Cargo.lock")
    if not registry or not registry <= samples.registry(root / "tee/Cargo.lock"):
        raise ValueError("unexpected crate resolution")
    run(["cargo","rustc","--offline","--locked","--release","-j1","--",
         "-L",f"dependency={verifier.parent}", "-L",f"dependency={imports}",
         "--extern",f"vstd={verifier.parent}/libvstd.rlib",
         "--extern",f"confined_boundary={imports}/libconfined_boundary.rlib",
         "--extern",f"interleaved={library}"], work)
    expected = "3 schedules; 6 checkpoints; 4 private records; 1 stopped session; 1 failed receipt flush; 15 quiet turns; all addressed FIFO bytes matched"
    for _ in range(2):
        if run([work / "target/release/interleaved-issued-vectors"], work).strip() != expected:
            raise ValueError("addressed outcome changed")
    return {"result":expected, "repetitions":2,
            "logical_addresses":[[0,7],[1,5]], "protected_owners":[19,23], "header_cuts":[2,3],
            "slot_one_finishes_first":True, "test_only_non_nitro_policy":True,
            "prelude_and_fixture_sha256":hashlib.sha256(source.encode()).hexdigest()}
