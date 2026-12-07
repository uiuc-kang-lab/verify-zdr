"""Add the public readiness exchange to a separately staged private completion caller."""
from hashlib import sha256
from pathlib import Path
import sys
from stage_private_ingress import HERE, replace


def stage(root):
    directory = root/"tee/nitro/examples/private-ingress-client"
    main = directory/"main.rs"
    src = main.read_bytes()
    if sha256(src).hexdigest() != "190333e0861d3e9021578a613db76c490391e183a1e15af06447f3360c9edbab":
        raise ValueError("expected the enrolled private completion main")
    src = replace(src.decode(),"#[allow(dead_code)] mod completion;",
                  "#[allow(dead_code)] mod completion;\nmod caller_input_ready;")
    src = replace(src,"    stdin.read_exact(&mut input[64..])?;",
                  "    caller_input_ready::confirm()?;\n    stdin.read_exact(&mut input[64..])?;")
    main.write_text(src)
    (directory/"caller_input_ready.rs").write_bytes((HERE/"caller_input_ready.rs").read_bytes())


if __name__ == "__main__":
    stage(Path(sys.argv[1]))
