"""Expose the protected pending order across returned public application operations."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = (HERE / "stage_pending_custody.py", HERE / "pending_custody.rs.in")
DELTAS = {"owned_application": 0, "committed_application": 0}
METHODS = {
    "application_steps.rs.in": ("submit", "server_receive", "client_receive", "progress", "returned", "complete"),
    "application_input_steps.rs.in": ("input", "dispatch_read"),
    "public_request_sizing.rs": ("write",),
}


def attach(root, committed=False):
    from stage_response_handoff import once
    article = (HERE / "pending_custody.rs.in").read_text()
    for filename, methods in METHODS.items():
        path = root.with_name(filename)
        source = path.read_text()
        if filename == "application_steps.rs.in":
            source = once(source, "fn has_prepared(&self,", article + "\nfn has_prepared(&self,")
        for method in methods:
            receiver = "app" if filename == "public_request_sizing.rs" else "self"
            start = source.index("fn " + method + ("<" if receiver == "app" else "("))
            end = source.index("\n    {", start) if receiver == "self" else source.index("\n{",start)
            header = source[start:end]
            header = once(header, "ensures ", f"ensures final({receiver}).preserves_pending(old({receiver})),\n            ")
            source = source[:start] + header + source[end:]
        path.write_text(source)
