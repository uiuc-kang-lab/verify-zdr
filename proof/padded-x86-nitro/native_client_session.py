"""Capture and replay a direct x86_64 client talking to the measured x86 Nitro service."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROFILE = HERE / "native-client-build.json"


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def selected_client(path):
    expected = json.loads(PROFILE.read_bytes())["client_sha256"]
    if sha(path) != expected:
        raise ValueError("different x86_64 client")
    return expected


def image_layout(client):
    data = client.read_bytes()
    if data[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<H", data, 18)[0] != 62:
        raise ValueError("expected x86_64 little-endian ELF")
    entry, phoff = struct.unpack_from("<QQ", data, 24)
    size, count = struct.unpack_from("<HH", data, 54)
    if size != 56:
        raise ValueError("unexpected ELF program header size")
    segments = [struct.unpack_from("<IIQQQQQQ", data, phoff+i*size) for i in range(count)]
    if any(s[0] == 3 for s in segments) or not any(
            typ == 1 and flags & 1 and va <= entry < va + length
            for typ, flags, _, va, _, length, _, _ in segments):
        raise ValueError("unexpected interpreter or entry point")
    root = (ROOT / "tee/nitro/aws-root.der").read_bytes()
    offset = data.index(root)
    mapped = [va+offset-start for typ, flags, start, va, _, length, _, _ in segments
              if typ == 1 and flags & 4 and not flags & 2 and start <= offset <= start+length-len(root)]
    if len(mapped) != 1 or data.count(root) != 1:
        raise ValueError("could not locate the unique read-only root certificate")
    return dict(entry=hex(entry), aws_root_virtual_address=hex(mapped[0]),
                aws_root_der_sha256=hashlib.sha256(root).hexdigest())


def replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError("collector or replay source changed at " + old)
    return source.replace(old, new)


def observe(client, policy, port, out):
    from capture import local
    digest = selected_client(client)
    checks = []

    class NativePeer(local.ClientPeer):
        def sendall(self, data):
            proc = Path("/proc") / str(self.child.pid) / "exe"
            if platform.machine() != "x86_64" or not proc.samefile(client) or sha(proc) != digest:
                raise ValueError("socket peer is running a different executable")
            super().sendall(data)
            checks.append([self.checked[-1], digest])

    from capture import capture
    capture(client, policy, port, out, client_sha256=digest, launcher=(), peer_factory=NativePeer)
    (out / "native-process.json").write_text(json.dumps(dict(machine=platform.machine(), checks=checks), indent=2)+"\n")


def launch(bundle, client, out):
    pins = dict(client_sha256=selected_client(client), image_sha256=sha(bundle / "service.eif"),
                policy_sha256=sha(bundle / "client-policy.json"))
    image = json.loads((HERE / "image-evidence.json").read_bytes())
    if pins["image_sha256"] != image["image_sha256"]:
        raise ValueError("different EIF before launch")
    base = (HERE / "host_capture.py").read_text()
    base = replace(base, "additional_pages=262 if cut else 512", "additional_pages=262")
    base = replace(base, "memory_mib=4620 if cut else 5120", "memory_mib=4620")
    base = replace(base, "'/tmp/v2-replay/measured-client:/client:ro'", repr(str(client.resolve()) + ":/client:ro"))
    base = replace(base, "'proof/padded-x86-nitro/capture.py',", "'proof/padded-x86-nitro/native_client_session.py','observe',")
    with tempfile.TemporaryDirectory() as tmp:
        host = Path(tmp) / "host.py"
        host.write_text(f"import sys\nsys.path.insert(0,{str(HERE)!r})\n"+base)
        subprocess.run([sys.executable, "-B", host, bundle.resolve(), out.resolve()], cwd=ROOT, check=True)
    session = out / "session"
    for capture in session.iterdir():
        if (out / capture.name).exists():
            raise ValueError("duplicate capture file " + capture.name)
        capture.rename(out / capture.name)
    session.rmdir()
    (out / "launch-inputs.json").write_text(json.dumps(pins, indent=2)+"\n")


def replay(verifier, verifier_sha, client, archive, second=None):
    import replay_session
    digest = selected_client(client)
    path = HERE / "replay_session.py"
    archives = [archive] if second is None else [archive, second]
    runs = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        extract = replay_session.observer(work)
        for folder in archives:
            proc = json.loads((folder / "native-process.json").read_bytes())
            if proc != dict(machine="x86_64", checks=[[stage, digest] for stage in ("offer","second","response")]):
                raise ValueError("missing native process identity at an inbound flight")
            run = replay_session.replay(work, verifier, verifier_sha, extract, folder, client_sha256=digest)
            pins = json.loads((folder / "launch-inputs.json").read_bytes())
            if pins != dict(client_sha256=digest, image_sha256=run["image_sha256"],
                            policy_sha256=sha(folder / "policy.json")):
                raise ValueError("launch inputs differ from replay")
            runs.append(run)
    rejected = 0
    if second is not None:
        receipts = [run["approval"]["offer_receipt"] for run in runs]
        if (runs[0]["module_id"] == runs[1]["module_id"] or receipts[0]["policy_sha256"] != receipts[1]["policy_sha256"]
                or any(receipts[0][key] == receipts[1][key] for key in ("challenge","responder_key"))):
            raise ValueError("expected distinct launches, challenges and keys under one policy")
        for i, folder in enumerate(archives):
            frames = replay_session.returns.frames((folder / "public-frames.bin").read_bytes())
            offer = bytes.fromhex(frames[1]["wire_hex"])[4:]
            try:
                replay_session.returns.padded.check_offer((folder / "policy.json").read_bytes(),
                    bytes.fromhex(receipts[1-i]["challenge"]), receipts[i]["verification_time"], offer,
                    receipts[i]["policy_sha256"], verifier_sha, verifier)
            except ValueError as exc:
                if str(exc) != "Nitro offer verifier rejected the offer":
                    raise
                rejected += 1
            else:
                raise ValueError("accepted the other session's challenge")
    return dict(native_client_sha256=digest, elf=image_layout(client), runs=runs, crossed_challenges_rejected=rejected,
                checker_sha256={p.name:sha(p) for p in [Path(__file__),PROFILE,path,HERE/"capture.py",HERE/"host_capture.py"]})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmds = cli.add_subparsers(dest="command", required=True)
    capture = cmds.add_parser("observe")
    for name, typ in (("client",Path),("policy",Path),("port",int),("out",Path)):
        capture.add_argument(name, type=typ)
    host = cmds.add_parser("launch")
    for name in ("bundle","client","out"):
        host.add_argument(name, type=Path)
    check = cmds.add_parser("replay")
    for name, typ in (("verifier",Path),("verifier_sha",str),("client",Path),("archive",Path)):
        check.add_argument(name, type=typ)
    check.add_argument("--second", type=Path)
    args = vars(cli.parse_args())
    action = args.pop("command")
    if action == "replay":
        print(json.dumps(replay(**args), indent=2, sort_keys=True))
    elif action == "launch":
        launch(**args)
    else:
        observe(**args)
