"""Stage the scoped roster and the measured write on the same verified application graph."""
from pathlib import Path
import shutil

import check_joined_issuer as joined
import scoped_issuer_rows as rows

HERE = joined.HERE
parent = joined.issuer.parent
RECEIPT = HERE / "joined-issuer-evidence.json"
WRITES = HERE / "returned_socket_write.rs"
INSTALL = HERE / "install_flushed.rs.in"
PARTS = HERE / "issuer_parts.rs.in"
LEND = HERE / "issuer_lend.rs.in"
INPUTS = (Path(__file__), Path(rows.__file__), rows.ROWS, RECEIPT, WRITES, INSTALL, PARTS, LEND)


def measured_io(root):
    # The extra ghost relation preserves an adapter's identity across write and
    # flush, including the original mutable application borrow. Other Io backends
    # use the default predicate. Check the entire strengthened boundary below.
    path = root.with_name("effects.rs")
    source = joined.once(path.read_text(), "pub trait Io {", """pub trait Io {
    #[verifier::prophetic] open spec fn site(&self, anchor:&Self)->bool { true }""")
    for method, receiver, type_name in (("fn write_all(", "self", "Self"), ("fn flush(", "self", "Self"),
                                        ("pub fn write_frame<", "io", "I"), ("pub fn write_second<", "io", "I")):
        if source.count(method) != 1:
            raise ValueError("different measured I/O signature " + method)
        start = source.index("ensures ", source.index(method)) + len("ensures ")
        source = source[:start] + f"forall|a:&{type_name}| #[trigger] final({receiver}).site(a)==old({receiver}).site(a),\n            " + source[start:]
    anchor = "    pub fn write_second<"
    source = joined.once(source, anchor, """    pub fn wire_bytes(&self) -> (bytes: [u8;48])
        ensures bytes@ == self.flight(),
    { self.flight }

""" + anchor)
    path.write_text(source)


def attach(work):
    archive = parent.stage.sockets.graph.reg.receipt(RECEIPT, "e4b3656ef04c69e8c387fb6136aef696f8c618f5a8943817f049aa4f746570c2")
    _, roster, entries = joined.attach(work)
    boundary = entries["confined_boundary"][0]
    if parent.sources.source_tree(boundary.parent) != archive["staged_trees_sha256"]["confined_boundary"]:
        raise ValueError("different measured writer or packet projection")
    measured_io(boundary)
    rows.attach(boundary)
    for app in joined.APPS:
        root = entries[app][0]
        if parent.sources.source_tree(root.parent) != roster["staged_trees_sha256"][app]:
            raise ValueError("different protected roster " + app)
        with root.open("a") as f:
            f.write("\nmod returned_socket_write;\n")
        shutil.copyfile(WRITES, root.with_name(WRITES.name))
        path = root.with_name(parent.stage.REGISTRY.name)
        parent.stage.add(path, "    /// A blocked handoff", INSTALL.read_text())
        parent.stage.add(path, "    pub fn new(app:A,members:Vec<bool>)", LEND.read_text())
        parent.stage.add(path, "impl<A,S:measured_server::Primitives", PARTS.read_text())
    return archive, roster, entries
