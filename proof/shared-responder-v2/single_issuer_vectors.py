"""Replay the enrolled split over the selected Snow implementation and framed I/O."""
import json
import shutil
from pathlib import Path

from check_retained_wire import HERE, ROOT, command, epoch, once

VECTOR = HERE / "single_issuer_vectors.rs.in"
OWNED = ROOT / "proof/ideal-attestation/owned_vectors.rs"
COINS = HERE / "retained_wire_vectors.rs"
LOCK = ROOT / "tee/Cargo.lock"
INPUTS = (VECTOR, OWNED, COINS, LOCK, Path(epoch.__file__).resolve(), ROOT / "tee/boundary/Cargo.toml")
EXPECTED = {
    "authorized_deliveries": 15, "partial_or_failed_writes": 8, "rejected_wire_or_reuse": 14,
    "roster_rejections": 3, "oversize_registrations_rejected": 1,
    "reference_deliveries": 1, "offer_failures": 215, "second_failures": 55,
    "short_first_frames": 52, "bad_first_flights": 1, "issuer_refusals": 1, "stopped_handles": 3,
}


def fixture():
    src = OWNED.read_text()
    src = once(src, "struct Evidence;", "struct Evidence(usize);")
    src = once(src, "Ok(binding.to_vec())", "self.0 += 1; Ok(binding.to_vec())")
    src = once(src, "let mut attest=Evidence;", "let mut attest=Evidence(0);")
    src = once(src, "let ready=owned::connect(enrolled,&mut io).result.unwrap();", """let mut nonce=[0u8;32];
    assert_eq!(effects::read_frame(&mut io,&mut nonce,32).unwrap(),32);
    let offered=owned::issue_offer(enrolled,&nonce).unwrap().write_offer(&mut io).unwrap();
    let mut first=[0u8;48];
    assert_eq!(effects::read_frame(&mut io,&mut first,48).unwrap(),48);
    let ready=owned::finish_offer(offered,&first).unwrap().write_second(&mut io).unwrap();
    assert_eq!(attest.0,1);""")
    src = once(src, "fn main(){", "fn enrolled_cases(){")
    coin_src = COINS.read_text()
    coins = coin_src[coin_src.index("#[derive(Clone)]"):coin_src.index("struct Marker(usize);")]
    return src + "\n" + coins + "\n" + VECTOR.read_text()


def native(work, boundary_root):
    cargo = work / "issuer-cargo"
    cargo.mkdir()
    boundary = cargo / "boundary"
    # Keep the staged verifier sources pristine while building their ordinary Rust erasure.
    shutil.copytree(boundary_root.parent, boundary / "src")
    epoch.package(cargo, boundary)
    source = cargo / "vectors.rs"
    source.write_text(fixture())
    manifest = cargo / "Cargo.toml"
    manifest.write_text(once(manifest.read_text(), str(epoch.VECTORS), str(source)))
    name = "measured-handshake-vectors"
    command(["cargo", "build", "--release", "--offline", "--target-dir", cargo / "target", "--bin", name], cargo)
    registry = epoch.registry(cargo / "Cargo.lock")
    if not registry or not registry <= epoch.registry(LOCK):
        raise ValueError("single-issuer replay resolved a package outside the selected release lock")
    lines = command([cargo / "target/release" / name], cargo).splitlines()
    if len(lines) != 2:
        raise ValueError("unexpected single-issuer replay output " + repr(lines))
    original, split = map(json.loads, lines)
    if original.keys() & split.keys() or original | split != EXPECTED:
        raise ValueError("incomplete single-issuer replay " + repr(lines))
    return original | split, len(registry)
