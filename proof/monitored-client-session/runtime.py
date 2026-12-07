"""Build the instrumented client against the selected native Rust primitives."""
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = runpy.run_path(str(ROOT / "proof/attested-client-session/check.py"))
once, capture = PARENT["once"], PARENT["capture"]


def run(work, lib):
    helper = runpy.run_path(str(ROOT / "proof/packaged-offer/build_helper.py"))
    build = work / "erased-session"
    build.mkdir()
    host = helper["sources"](build)
    crate = host / "boundary/Cargo.toml"
    crate.write_text(once(crate.read_text(), str(build/"stage/boundary/lib.rs"), str(lib)))
    native = (ROOT / "tee/nitro/src/protocol.rs").read_text()
    primitives = native[native.index("struct StreamIo<'a,S>"):native.index("// Compatibility adapter only")]
    code = once((HERE/"vectors.rs").read_text(), "// STREAM_AND_RECEIPT_PRIMITIVES", primitives)
    (host/"session_probe.rs").write_text(code)
    manifest = host / "Cargo.toml"
    vstd_path = json.dumps(str(ROOT / ".tools/verus-source/source/vstd"))
    cfg = once(manifest.read_text(), "[dependencies]", "[dependencies]\nvstd={path=" + vstd_path + ",default-features=false}")
    manifest.write_text(once(cfg, ',features=["vendored"]', '') +
                        '\n[[bin]]\nname="monitored-session-probe"\npath="session_probe.rs"\n')
    metadata = json.loads(capture(["cargo","metadata","--format-version","1","--offline"],host)[1])
    dependencies = helper["registry_packages"](host/"Cargo.lock")
    if not dependencies or not dependencies <= helper["registry_packages"](helper["LOCK"]):
        raise ValueError("different offline probe dependencies")
    capture(["cargo","build","--locked","--offline","--bin","monitored-session-probe"],host)
    artifact = Path(metadata["target_directory"]) / "debug/monitored-session-probe"
    archive = ROOT/"tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"
    output = json.loads(capture([artifact, archive],host)[1])
    if output != dict(stops=6,historical_document_bytes=archive.stat().st_size,
                      offer_payload_bytes=176+archive.stat().st_size,archived_offer_consumed=True,
                      archived_offer_verifier_calls=0,stdout_capabilities=0):
        raise ValueError("unexpected monitored stop result")
    return output
