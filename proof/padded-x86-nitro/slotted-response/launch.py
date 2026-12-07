"""Run the candidate through the original client launcher and trace parent VSOCK returns."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ARTICLE = HERE.parent
sys.path.insert(0, str(ARTICLE))
import native_client_session as native


def launch(bundle, client, output):
    # Give the original launcher a separate candidate profile and trace the
    # existing relay. The original launcher still pins the client and EIF.
    if native.sha(bundle / "client-policy.json") != native.sha(HERE / "policy.json"):
        raise ValueError("different candidate client policy")
    with tempfile.TemporaryDirectory() as temp:
        profile = Path(temp)
        (profile / "image-evidence.json").symlink_to(HERE / "image-evidence.json")
        source = (ARTICLE / "host_capture.py").read_text()
        trace = '["strace","-ff","-ttt","-T","-yy","-s","0","-o",str(out/"relay.trace"),' \
                '"-e","trace=recvfrom,sendto,connect,accept4",relay,addr,str(cid)]'
        source = native.replace(source, "relay_command = [relay,addr,str(cid)]", "relay_command = " + trace)
        (profile / "host_capture.py").write_text(f"import sys\nsys.path.insert(0,{str(ARTICLE)!r})\n" + source)
        saved = native.HERE
        try:
            native.HERE = profile
            native.launch(bundle, client, output)
        finally:
            native.HERE = saved


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle", "client", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    launch(args.bundle.resolve(), args.client.resolve(), args.output.resolve())
