"""Join finite endpoint capabilities with concrete framed Noise packet contracts."""

import hashlib
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent / "owned-duplex-session"
TRAFFIC = HERE.parent / "duplex-traffic-keys"
WITNESSES = ("pub fn authorize<'a,", "pub fn authorize_at_decision<'a,")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def carry_receive(lib):
    path = lib.with_name("monitored_client_session.rs")
    source = path.read_text()
    parent = runpy.run_path(str(OWNED / "stage.py"))
    erasures = {}
    clause = "&& #[trigger] t.incoming(encrypted_response)==Some(response)"
    for head in WITNESSES:
        body = parent["function"](source, head)
        prefix = "    let ghost receive=choose|t:Channel<A,N>|"
        start = body.index(prefix)
        stop = body.index("let ghost h=History", start)
        selection = body[start:stop]
        after = parent["once"](
            selection, clause, "&& crate::traffic::unchanged(send,t)\n        " + clause
        )
        strengthened = parent["once"](body, selection, after)
        before_tokens = parent["normalized"](body)
        if before_tokens != parent["normalized"](strengthened):
            raise ValueError("changed executable body in " + head)
        source = parent["once"](source, body, strengthened)
        erasures[head] = hashlib.sha256("\n".join(before_tokens).encode()).hexdigest()
    path.write_text(source)
    return erasures


def extend(lib, work):
    runpy.run_path(str(TRAFFIC / "stage.py"))["extend"](lib, work)
    erasures = carry_receive(lib)
    module = "owned_noise_exchange"
    if lib.with_name(module + ".rs").exists():
        raise ValueError("duplicate Noise exchange module")
    shutil.copyfile(HERE / "exchange.rs", lib.with_name(module + ".rs"))
    with lib.open("a") as out:
        out.write("\n#[cfg(verus_keep_ghost)] pub mod " + module + ";\n")
    return lib, erasures


def stage(work):
    lib, copies = runpy.run_path(str(OWNED / "stage.py"))["stage"](work / "owned")
    incoming, erasures = extend(lib, work / "traffic")
    return incoming, erasures
