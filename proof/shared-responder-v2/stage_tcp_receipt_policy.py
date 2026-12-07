"""Attach the positive-send policy to the existing per-arm observation journal."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "tcp_receipt_policy.rs"
INPUTS = (Path(__file__), ARTICLE)
BODIES = 6


def route(root):
    observer = root.with_name("general_receipt_observer.rs")
    src = observer.read_text()
    anchor = "proof fn observe<A,Q:Policy>("
    dest = root.with_name(ARTICLE.name)
    if src.count(anchor)!=1 or "pub(crate) "+anchor in src or dest.exists():
        raise ValueError("unexpected per-arm receipt observation source")
    observer.write_text(src.replace(anchor, "pub(crate) "+anchor))
    dest.write_bytes(ARTICLE.read_bytes())
    with root.open("a") as out:
        out.write("\npub mod tcp_receipt_policy;\n")
