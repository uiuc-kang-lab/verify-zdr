"""Stage the protected enrollment operation and share the issued peer's ordinary open and seal paths."""
import shutil

import check_paired_external as paired

sockets = paired.sockets
once = sockets.stage.once
HERE = sockets.HERE
GRANT = HERE / "registered_packet_grant.rs.in"
PACKET = HERE / "registered_packet.rs.in"
SUBMIT = HERE / "registered_submission.rs.in"
RECEIPT = HERE / "paired-external-evidence.json"


def stage(work):
    receipt = sockets.graph.reg.receipt(RECEIPT, "cb8a5ff07c01010099f6ef7f2947b80a015ec5b53d08fb3fa2eab5954b72fb84")
    _, entries = sockets.stage.stage(work)
    name = str(paired.RECEIPT.relative_to(sockets.prior.parent.ROOT))
    predecessor = sockets.graph.reg.receipt(paired.RECEIPT, receipt["source_sha256"][name])
    for crate, digest in predecessor["staged_trees_sha256"].items():
        if sockets.prior.sources.source_tree(entries[crate][0].parent) != digest:
            raise ValueError("different predecessor source tree " + crate)
    for crate, digest in predecessor["staged_sources_sha256"].items():
        if sockets.parent.base.sha(entries[crate][0]) != digest:
            raise ValueError("different predecessor source file " + crate)
    root = entries[sockets.prior.stage.APP][0]
    shutil.copyfile(paired.ARTICLE, root.with_name(paired.ARTICLE.name))
    root.write_text(root.read_text() + "\npub mod paired_external;\n")
    if sockets.prior.sources.source_tree(root.parent) != receipt["committed_application_sha256"]:
        raise ValueError("different paired application before private submission")
    install(entries)
    return receipt, entries


def install(entries):
    effects = entries["confined_boundary"][0].with_name("effects.rs")
    src = effects.read_text()
    grant = src.index("pub fn external_grant<")
    src = src[:grant] + once(src[grant:], "ensures final(r).consumed(),", """ensures final(r).consumed(),
        final(r).producer().calls()==old(r).producer().calls() || invocation(*old(r),t,wire@,final(r).producer()),""")
    close = "Some(ExternalGrant{owner,session,first,second,wire:cipher,request,record})\n}\n}"
    effects.write_text(once(src, close, close + "\n" + GRANT.read_text()))

    root = entries["external_continuation"][0]
    src = root.read_text()
    legacy = src.index("pub fn answer<K:Aead>(mut self, mut primitive:K, grant:ExternalGrant)")
    start = src.index("        let ghost prefix=self.prefix();", legacy)
    release = src.index("        let record=grant.release", start)
    end = src.index("        Some(result)\n", release) + len("        Some(result)\n")
    # Move the two existing operations verbatim so each entry point opens and seals once.
    parts = once(PACKET.read_text(), "        OPEN_PACKET\n", src[start:release])
    parts = once(parts, "        SEAL_GRANT\n", src[release:end])
    src = src[:start] + """        let p=self.open_packet(&mut primitive)?;
        p.seal_grant(primitive,grant)
""" + src[end:]
    src = once(src, "pub struct ExternalWriter {", parts + "\npub struct ExternalWriter {")
    root.write_text(src + "\n" + SUBMIT.read_text())
