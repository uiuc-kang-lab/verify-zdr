"""Check and replay V2 public frame prefixes from the retained TCP/VSOCK call returns."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SESSION = HERE / "returned-session"
PROJECTOR = PROOF / "padded-prefix-projection/projection.rs"
BOUNDARY = PROOF / "padded-vm2-interruption-proof/check.py"
IDENTITY = PROOF / "padded-rank-joint-law/check.py"
NAMES = ("challenge", "offer", "first", "second", "request", "response", "receipt", "eof")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(work):
    audit = runpy.run_path(str(HERE / "replay_returns.py"))
    trace = audit["validate"](SESSION)
    wire = (SESSION / "public-frames.bin").read_bytes()
    frames = [bytes.fromhex(row["wire_hex"]) for row in audit["frames"](wire)]
    if frames[6][4:] != hashlib.sha256(frames[5][4:]).digest():
        raise ValueError("receipt differs from hash of the prior response ciphertext")
    rows = []
    for ordinal, cut in enumerate(trace["cuts"]):
        if ordinal != cut["ordinal"]:
            raise ValueError("return order changed")
        rows.append([NAMES.index(cut["phase"]), ("client_loopback", "guest_vsock").index(cut["leg"]),
                     ("recv", "send").index(cut["method"]), cut["frame_offset"] or 0,
                     cut["stream_offset"], cut["requested"], cut["returned"]])
    (work / "cuts.tsv").write_text("".join(" ".join(map(str, row))+"\n" for row in rows))
    (work / "capture.bin").write_bytes(wire)
    shutil.copyfile(PROJECTOR, work / "projection.rs")
    for name in ("returned_prefix.rs", "prefix_replay.rs"):
        shutil.copyfile(HERE / name, work / name)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = runpy.run_path(str(IDENTITY))["tools_identity"](verus)
    driver = runpy.run_path(str(BOUNDARY))
    exports, rebuilt = driver["boundary"](work, verus)
    cmd = [verus, "--edition=2021", "--num-threads", "1", "--triggers-mode", "silent",
           "--import", f"confined_boundary={exports}/confined_boundary.vir",
           "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib"]
    main = work / "lib.rs"
    main.write_text("pub mod projection; pub mod returned_prefix;\n")
    cmd += ["--crate-type", "lib", "--crate-name", "successor_prefix"]
    checked = driver["strict"]([*cmd, "--no-cheating", "--compile", main], work)
    toolkit = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent)).resolve()
    rustc = subprocess.check_output(["rustup", "which", "rustc"], text=True).strip()
    search = [arg for directory in (toolkit, exports, work) for arg in ("-L", f"dependency={directory}")]
    subprocess.run([rustc, "--edition=2021", *search, "--extern", f"vstd={toolkit}/libvstd.rlib",
                    "--extern", f"successor_prefix={work}/libsuccessor_prefix.rlib", work/"prefix_replay.rs",
                    "-o", work/"project"], check=True, cwd=work)
    outputs = subprocess.check_output([work / "project"], cwd=work, text=True).splitlines()
    if len(outputs) != len(rows):
        raise ValueError("native return count changed")
    prefix = 0
    cuts = []
    for ordinal, (cut, line) in enumerate(zip(trace["cuts"], outputs, strict=True)):
        seq, seen, header, payload, stream = map(int, line.split())
        ingress = cut["method"] == "recv"
        count = cut["returned"]
        prefix += count if ingress else 0
        if seq != ordinal or seen != prefix or stream != cut["stream_offset"] + count:
            raise ValueError("global byte prefix or per-stream offset mismatch")
        at = cut["frame_offset"] or 0
        expected_header = min(4, at+count) - min(4, at)
        if header != expected_header or header+payload != count:
            raise ValueError("wrong header or payload contribution")
        cuts.append(dict(call=seq, phase=cut["phase"], leg=cut["leg"], method=cut["method"],
                         global_ingress_bytes=seen, returned_header=header, returned_payload=payload,
                         local_stream_bytes=stream))
    controls = []
    path = work / "returned_prefix.rs"
    original = path.read_text()
    for label, fn, old, new in (
        ("count_prefix_header_again", "check", "let h=prefix.header-header_before;", "let h=prefix.header;"),
        ("accept_another_returned_fragment", "check", "if !confined_boundary::policy::same_bytes(part,observed)",
         "if false && !confined_boundary::policy::same_bytes(part,observed)"),
        ("frame_receipt_as_response_bytes", "at_return", "Export::Receipt{received:response}",
         "Export::Record{ciphertext:response}"),
    ):
        if original.count(old) != 1:
            raise ValueError(label)
        path.write_text(original.replace(old, new))
        try:
            code, log = driver["run"]([*cmd, "--verify-only-module", "returned_prefix", "--verify-function", fn, main], work)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|possible arithmetic underflow/overflow)", log, re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error", log, re.M | re.I):
            raise ValueError(label+"\n"+log[-2500:])
        controls.append({"change": label, "target": fn, "error": error[1]})
    paths = [Path(__file__).resolve(), HERE/"returned_prefix.rs", HERE/"prefix_replay.rs", HERE/"replay_returns.py",
             PROOF/"padded-client-successor"/"dev_session.py", PROJECTOR, PROJECTOR.with_name("evidence.json"),
             SESSION/"socket-returns.json", SESSION/"public-frames.bin", SESSION/"summary.json", SESSION/"policy.json",
             HERE/"policy.json", PROOF/"padded-client-successor/runtime-evidence.json",
             ROOT/"tee/release/observer_tcp_returns.py", ROOT/"tee/release/observe_client_session.py",
             ROOT/"tee/release/padded_qualification.py", BOUNDARY, IDENTITY, *sorted((ROOT/"tee/boundary/src").rglob("*.rs"))]
    pins = {str(path.relative_to(ROOT)): sha(path) for path in paths}
    return {"verified": {"fresh_boundary": rebuilt, "projector_and_return_bridge": checked}, "toolchain": identity,
            "strict_flags": ["--no-cheating", "--compile"], "inputs_sha256": pins,
            "exports_sha256": {name: sha(exports/name) for name in ("confined_boundary.vir", "libconfined_boundary.rlib")},
            "wire_bytes": len(wire), "calls_and_public_bytes_sha256": trace["calls_and_public_bytes_sha256"],
            "returned_cuts": cuts, "mutations": controls}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="successor-v2-prefix-") as tmp:
        print(json.dumps(verify(Path(tmp)), indent=2, sort_keys=True))
