"""Check the operational prefix against the source definitions of the public issuer."""

from pathlib import Path
import re
import subprocess
import tempfile


def section(text, first, end):
    if text.count(first) != 1 or text.count(end) != 1:
        raise ValueError("ambiguous declaration " + first)
    return text[text.index(first) : text.index(end)]


def projection_source(root, article):
    def read(name):
        return (root / name).read_text()

    public = read("proof/ideal-attestation/public_context_bootstrap.rs")
    issuer = read("proof/application-issuance-refinement/refinement.rs")
    joint = read("proof/ideal-attestation/joint_environment.rs")
    offer = read("tee/boundary/src/offer.rs")
    # SetupPrefix is solely an ignored closure argument of disclose(). Generalize
    # its type in the declaration; the original closure body remains byte-for-byte.
    publish = section(issuer, "pub enum Return {", "pub open spec fn inputs")
    head = "fn disclose()"
    if publish.count(head) != 1 or "|_:(),_:SetupPrefix,c:Option<Claim>" not in publish:
        raise ValueError("changed issuer interface")
    publish = publish.replace(head, "fn disclose<SetupPrefix>()")
    lines = [
        line
        for line in joint.splitlines()
        if line.startswith(("pub type Bytes =", "pub type Publish<"))
    ]
    limits = [
        line
        for line in offer.splitlines()
        if line.startswith("pub const MAX_EVIDENCE:")
    ]
    if len(lines) != 2 or len(limits) != 1:
        raise ValueError("missing source definitions")
    return "\n".join(
        [
            "use vstd::prelude::*;",
            "mod offer { use vstd::prelude::*; verus! {",
            *limits,
            "} }",
            "verus! {",
            *lines,
            section(public, "pub struct Claim{", "pub trait Issuer{"),
            section(issuer, "pub enum VisibleOperation {", "pub open spec fn segment"),
            publish,
            article,
            "}",
        ]
    )


def verify(root, article, verus):
    base = projection_source(root, article.read_text())
    cases = [
        ("positive", "", ""),
        (
            "pending_published_as_missing",
            "Device::Pending => None,\n            Device::LinuxError(_) => Some(None)",
            "Device::Pending => Some(None),\n            Device::LinuxError(_) => Some(None)",
        ),
        (
            "returned_error_is_setup_denial",
            "Device::LinuxError(_) => Some(Return::Missing),",
            "Device::LinuxError(_) => Some(Return::Denied),",
        ),
        (
            "clear_poison_after_failure",
            "observed(poison || d is LinuxError,xs.skip(1))",
            "observed(poison,xs.skip(1))",
        ),
    ]
    counts = {}
    with tempfile.TemporaryDirectory(prefix="nsm-prefix-") as tmp:
        source = Path(tmp) / "prefix.rs"
        for name, before, after in cases:
            if before and base.count(before) != 1:
                raise ValueError("ambiguous mutation " + name)
            source.write_text(base.replace(before, after) if before else base)
            cmd = [
                str(verus),
                "--crate-type=lib",
                "--no-cheating",
                "--num-threads",
                "1",
                str(source),
            ]
            result = subprocess.run(
                cmd, cwd=tmp, capture_output=True, text=True, timeout=120
            )
            log = result.stdout + result.stderr
            m = re.search(r"verification results:: (\d+) verified, (\d+) errors?", log)
            if (
                not m
                or "warning:" in log
                or (
                    before
                    and (
                        result.returncode == 0
                        or int(m[2]) == 0
                        or not re.search(
                            r"error: (assertion failed|postcondition not satisfied)",
                            log,
                        )
                    )
                )
                or (not before and (result.returncode != 0 or int(m[2]) != 0))
            ):
                raise ValueError(name + "\n" + log)
            counts[name] = int(m[1]) if not before else "rejected at proof obligation"
    return counts
