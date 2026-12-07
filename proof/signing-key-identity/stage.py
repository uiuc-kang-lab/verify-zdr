"""Stage the original point filter and the online Normalizer interface."""

from hashlib import sha256
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = ROOT / "tee/boundary/src"
TRAIT = """pub trait Normalizer {
    spec fn identity(point:Seq<u8>)->Seq<u8>;
    fn normalize(&self, point:&[u8])->(key:Vec<u8>)
        ensures key@==Self::identity(point@);
}"""


def item(source, start):
    begin = source.index(start)
    body = source.index("{", begin)
    depth = 1
    for end in range(body + 1, len(source)):
        depth += (source[end] == "{") - (source[end] == "}")
        if depth == 0:
            return source[begin : end + 1]
    raise ValueError("unterminated pinned source item")


def stage(work):
    work.mkdir(parents=True, exist_ok=True)
    for name in ("signing_key_identity.rs", "field.rs"):
        shutil.copy(HERE / name, work / name)
    source = (SOURCE / "p384_signature.rs").read_text()
    end = item(source, "pub fn canonical_point(")
    body = source[: source.index(end) + len(end)].split("verus! {", 1)[1]
    if "pub fn canonical_point(" not in body or body.count("verus!") != 0:
        raise ValueError("unexpected original point filter boundary")
    (work / "p384_signature.rs").write_text(
        "use vstd::prelude::*;\n#[cfg(verus_keep_ghost)] use crate::attestation_parser::be;\n"
        + "verus! {"
        + body
        + "}\n"
    )
    parser = (SOURCE / "attestation_parser.rs").read_text()
    (work / "attestation_parser.rs").write_text(
        "use vstd::prelude::*;\nverus! {\n" + item(parser, "pub open spec fn be(") + "\n}\n"
    )
    adapter = ROOT / "proof/online-signing-adapter/adapter.rs"
    if adapter.exists() and item(adapter.read_text(), "pub trait Normalizer") != TRAIT:
        raise ValueError("adapter Normalizer has changed")
    (work / "online_signing_adapter.rs").write_text(
        "use vstd::prelude::*;\nuse alloc::vec::Vec;\nverus! {\n" + TRAIT + "\n}\n"
    )
    lib = work / "lib.rs"
    lib.write_text(
        "extern crate alloc;\npub mod attestation_parser;\npub mod p384_signature;\n"
        "pub mod online_signing_adapter;\npub mod signing_key_identity;\n"
    )
    return lib


def trait_hash():
    return sha256(TRAIT.encode()).hexdigest()
