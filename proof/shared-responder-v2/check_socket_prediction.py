#!/usr/bin/env python3
"""Replay a public packet-size strategy across the two V2 application dispatchers."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import stage_socket_prediction as stage

parent = stage.parent
sources = parent.parent
graph = sources.previous.parent
base = parent.base
HERE = stage.HERE
VECTORS = HERE / "socket_prediction_vectors.rs"
EXPECTED = "public predictions across eight overlapping client calls, five stopped headers and three paired checkpoint returns"


def with_records(function):
    function = stage.once(function, "mut d: Deployment) {", """mut d: Deployment) -> Vec<Vec<u8>> {
    let mut private = Vec::new();""")
    function = stage.once(function, "let bytes = &delivered[0];", "let bytes = &delivered[0];\n        private.push(bytes.clone());")
    return function.rstrip().removesuffix("}") + "    private\n}\n"


def fixture():
    owned = sources.VECTORS.read_text()
    start = owned.index("fn selected_model(")
    model = owned[start:owned.index("fn main()", start)]
    main = parent.fixture()
    main = stage.once(main, model, with_records(model))
    main = stage.once(main, "selected_model(&weights, &model, d);", f'''let baseline = selected_model(&weights, &model, d);
    predicted::compare(&d, &model);
    assert_eq!(predicted::selected_model(&weights, &model, d), baseline);
    println!({json.dumps(EXPECTED)});''')
    shared = (owned[:owned.index("fn encrypted(")] + owned[owned.index("struct Echo {"):owned.index("// An independent ordinary client")]
              + owned[owned.index("fn issue<"):owned.index("fn pair(")])
    reads = parent.VECTORS.read_text().split("fn received_receipts(")[0]
    committed_model = stage.once(with_records(model), "fn selected_model(", "pub fn selected_model(")
    committed_model = stage.once(committed_model, "        4,\n        4,\n", """        4,
        4,
        Prediction { request_body: 13, response_body: 0 },
""")
    predicted = (shared + reads + committed_model).replace("owned_application", stage.APP)
    return main + "\nmod predicted {\nuse super::*;\nuse committed_application::socket_prediction::Prediction;\n" + predicted + VECTORS.read_text() + "\n}\n"


CONTROLS = [
    ("ignore_request_prediction", "application_steps.rs.in", "Sessions::submit", "self.prediction.packet(Role::Request,ep.request)", "record.clone()"),
    ("send_private_result", "application_steps.rs.in", "Sessions::respond", "w.order.prediction.packet(Role::Response,ep.response)", "{let mut v=Vec::new();v.extend_from_slice(p.bytes_ref());v}"),
    ("use_request_size_for_response", "socket_prediction.rs", "Prediction::packet", "(self.response_body, 10usize)", "(self.request_body, 10usize)"),
    ("route_private_validation_to_dummy", "application_steps.rs.in", "Order::private_status", "records::validate_response(p.bytes_ref(),", "records::validate_response(&self.prediction.packet(Role::Response,self.ep.response),"),
]


def reject(work, root, flags):
    for label, file, method, old, new in CONTROLS:
        selection = ["--verify-root"] if file.endswith(".in") else ["--verify-only-module", "socket_prediction"]
        graph.reg.enrolled.reject(work, root.with_name(file), {label: (old, new)}, [*flags, *selection, "--verify-function", method, root])


def native(work, entries, weights):
    _, packages = sources.previous.native(work, entries, weights)
    cargo = work / "cargo"
    target = cargo / "target"
    (cargo / "vectors.rs").write_text(fixture())
    sources.command(["cargo", "build", "--release", "--offline", "--target-dir", target, "--bin", "measured-handshake-vectors"], cargo)
    lines = sources.command([target / "release/measured-handshake-vectors", weights], cargo).strip().splitlines()
    if lines != [EXPECTED, parent.EXPECTED, sources.EXPECTED]:
        raise ValueError("different public prediction execution: " + repr(lines))
    return packages


def replay(work, weights):
    receipt, entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(sources.command(["rustup", "which", "rustc"], work).strip())
    trees = {k: sources.source_tree(parent.ROOT / k) for k in receipt["native_trees_sha256"]}
    if (base.sha(rustc) != receipt["rustc_sha256"] or trees != receipt["native_trees_sha256"]
            or any(base.sha(verus.parent / k) != h for k, h in receipt["tools_sha256"].items())
            or base.sha(weights) != receipt["public_checkpoint_sha256"]):
        raise ValueError("different tools, native source or checkpoint")
    extra = ("approved_first", "client_stream_io", "client_stream", "owned_application", stage.APP)
    counts = graph.verify(work, {k: v for k, v in entries.items() if k not in extra}, verus)
    ex = work / "exports"
    for name in extra:
        root, deps = entries[name]
        flags = [verus, "--rlimit", "60", "--num-threads", "3", "--triggers-mode", "silent", "--crate-type", "lib",
                 "--crate-name", name, "-L", f"dependency={ex}", "--out-dir", ex, *graph.libraries(ex, deps, verify=True)]
        counts[name] = base.strict([*flags, "--no-cheating", "--compile", "--export", ex / (name + ".vir"), root], work)
    if {k: v for k, v in counts.items() if k != stage.APP} != receipt["verified"]:
        raise ValueError("different parent verification counts")
    reject(work, root, flags)
    packages = native(work, entries, weights)
    files = [Path(__file__), Path(stage.__file__), stage.RECEIPT, stage.DUMMY, VECTORS, HERE / "socket_prediction.rs", HERE / "socket_comparison.rs"]
    return {"verified": counts, "committed_application_sha256": sources.source_tree(root.parent),
            "source_sha256": {str(p.relative_to(parent.ROOT)): base.sha(p) for p in files},
            "registry_packages": packages, "native_execution": EXPECTED,
            "rejected_changes": sorted(row[0] for row in CONTROLS),
            **{k: receipt[k] for k in ("native_trees_sha256", "public_checkpoint_sha256", "rustc_sha256", "tools_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp), args.weights.resolve()), indent=2, sort_keys=True))
