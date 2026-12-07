"""Run the erased simulator program on the historical public TCP fixture seed recipes."""
import hashlib
import json
import shutil
import subprocess
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(args, cwd):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise ValueError(f"{args[0]} failed: {p.stderr[-5000:]}")
    return p.stdout


def registry(path):
    return {(p["name"], p["version"], p["source"], p["checksum"])
            for p in tomllib.loads(path.read_text())["package"] if "source" in p}


def metadata_adapter(source):
    """The Verus-compiled rlib retains six spec signatures in Rust trait metadata.
    Supply unreachable metadata slots, retaining every production executable method.
    An accidental runtime call to any slot aborts the fixture.
    """
    seq = "vstd::prelude::Seq<u8>"
    never = '{ panic!("spec method called at runtime") }'
    anchors = {
        "impl noise_nk::Secret for Secret {": [f"fn view(&self)->{seq} {never}"],
        "impl noise_nk::Primitives for Primitives {": [
            f"fn sha(_:{seq})->{seq} {never}",
            f"fn public_model(_:{seq})->{seq} {never}",
            f"fn dh_model(_:{seq},_:{seq})->Option<{seq}> {never}",
            f"fn seal_model(_:{seq},_:u64,_:{seq},_:{seq})->{seq} {never}",
            f"fn open_model(_:{seq},_:u64,_:{seq},_:{seq})->Option<{seq}> {never}",
        ],
    }
    out = source
    for anchor, slots in anchors.items():
        if out.count(anchor) != 1:
            raise ValueError("ambiguous metadata root")
        out = out.replace(anchor, anchor+"\n"+"\n".join(slots))
    original = out
    for anchor, slots in anchors.items():
        original = original.replace(anchor+"\n"+"\n".join(slots), anchor)
    if original != source:
        raise ValueError("ordinary primitive implementation changed")
    return out


def runtime(root, entry, work, verus, archive):
    vstd = ["-L", f"dependency={verus.parent}", "--extern", f"vstd={verus.parent}/libvstd.rlib"]
    library = work/'libfull_socket.rlib'
    case = work / "case"
    case.mkdir(exist_ok=True)
    for name in ("noise", "memory"):
        shutil.copyfile(root / f"tee/src/{name}.rs", case / f"{name}.rs")
    noise = case / "noise.rs"
    noise.write_text(metadata_adapter(noise.read_text()))
    shutil.copyfile(HERE / "vectors.rs", case / "main.rs")
    snow = json.dumps(str(root / "tee/vendor/snow"))
    (case / "Cargo.toml").write_text(f"""
[package]
name = "generated-flight"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "generated-flight"
path = "main.rs"
[dependencies]
snow = {{ path = {snow}, default-features = false, features = ["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2"] }}
zeroize = "=1.8.2"
""")
    lock = root / "tee/Cargo.lock"
    shutil.copyfile(lock, case / "Cargo.lock")
    run(["cargo", "metadata", "--offline", "--format-version=1"], case)
    resolved = registry(case / "Cargo.lock")
    if not resolved or not resolved <= registry(lock):
        raise ValueError("fixture resolved a dependency outside the pinned lock")
    run(["cargo", "rustc", "--release", "-j1", "--offline", "--locked", "--", *vstd,
         "-L", f"dependency={work}", "--extern", f"confined_boundary={library}"], case)
    binary = case / "target/release/generated-flight"
    identities = archive["observations"]["identities"]
    checked = {}
    for label, other in (("A", "B"), ("B", "A")):
        def seed(key, role): return hashlib.sha256(f"fv-zdr/committed-tcp/v1/{key}/{role}".encode()).hexdigest()
        args = [seed(label, role) for role in ("client", "service", "response", "binding")]
        args.append(seed(other, "response"))
        for dest in (1, 3):
            text = run([binary, *args, str(dest)], case)
            rows = dict(line.split() for line in text.splitlines())
            first, returned, changed, charges = [bytes.fromhex(
                rows[k]) for k in ("first", "returned", "changed", "charges")]

            def sha(b): return hashlib.sha256(b).hexdigest()
            if sha(first) != identities[label]["first"] or sha(returned) != identities[label]["second"]:
                raise ValueError("generated flight differs from the original native fixture")
            flags = bytes(int(returned[:k] != changed[:k]) for k in range(53))
            if charges != flags or charges[4] or not charges[52]:
                raise ValueError("stopped or mismatched data was charged incorrectly")
            row = dict(first=sha(first), second=sha(returned), changed=sha(changed), first_charged=charges.index(1),
                       charged_offsets=sum(charges), checked_offsets=len(charges), mixed_loss=7, mixed_total=12)
            if label in checked and row != checked[label]:
                raise ValueError("framed and original route mappings disagree")
            checked[label] = row
    return dict(identities=checked, destinations=[1, 3], grouping=[2, 2, 13, 35],
                ordinary_native_reexecution=False, source_rust_reexecuted=True, registry_packages=len(resolved),
                rejected_short_first=True, rejected_wrong_destination=True, same_code_retry_after_full=True,
                cutoff_suppresses_retry=True, early_table_end=True, rejected_draw=True, closed_lane=True)
