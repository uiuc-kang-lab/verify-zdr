"""Observe the pinned native client's sendto sites during a non-debug Nitro session."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from native_client_session import HERE, ROOT, replace, selected_client, sha


def launch(bundle, client, out, observer_script=Path(__file__)):
    digest = selected_client(client)
    image = sha(bundle / "service.eif")
    if image != json.loads((HERE / "image-evidence.json").read_bytes())["image_sha256"]:
        raise ValueError("different EIF before launch")
    source = (HERE / "host_capture.py").read_text()
    source = replace(source, "additional_pages=262 if cut else 512", "additional_pages=262")
    source = replace(source, "memory_mib=4620 if cut else 5120", "memory_mib=4620")
    start = source.index("        command = [")
    end = source.index("        with (proxy", start)
    source = source[:start] + f"""        command = [sys.executable,'-B',{str(observer_script.resolve())!r},'observe',
                   {str(client.resolve())!r},str(bundle/'client-policy.json'),str(port),str(out/'session')]
""" + source[end:]
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "host.py"
        script.write_text(f"import sys\nsys.path.insert(0,{str(HERE)!r})\n" + source)
        subprocess.run([sys.executable, "-B", script, bundle.resolve(), out.resolve()], cwd=ROOT, check=True)
    session = out / "session"
    for path in session.iterdir():
        path.rename(out / path.name)
    session.rmdir()
    (out / "launch-inputs.json").write_text(json.dumps(dict(client_sha256=digest, image_sha256=image,
        policy_sha256=sha(bundle / "client-policy.json")), indent=2) + "\n")


def observe(client, policy, port, out):
    from capture import capture, local
    digest = selected_client(client)
    process, samples = [], []

    class TracedPeer(local.ClientPeer):
        def sendall(self, data):
            proc = Path("/proc") / str(self.child.pid)
            if not (proc / "exe").samefile(client) or sha(proc / "exe") != digest:
                raise ValueError("different traced peer")
            fields, = [row.split() for row in (proc / "maps").read_text().splitlines()
                       if row.split()[1] == "r-xp" and int(row.split()[4]) == client.stat().st_ino
                       and Path(row.split(maxsplit=5)[5]).samefile(client)]
            peer_port = self.stream.getpeername()[1]
            local_port = self.stream.getsockname()[1]
            inode, = [row.split()[9] for row in (proc / "net/tcp").read_text().splitlines()[1:]
                      if row.split()[1:4] == [f"0100007F:{peer_port:04X}",f"0100007F:{local_port:04X}","01"]]
            fd, = [int(p.name) for p in (proc / "fd").iterdir() if os.readlink(p) == f"socket:[{inode}]"]
            samples.append(dict(pid=self.child.pid, fd=fd, inode=int(inode), map_range=fields[0],
                                map_offset=int(fields[2],16)))
            super().sendall(data)
            process.append([self.checked[-1],digest])

    trace = out / "client.trace"
    capture(client, policy, port, out, client_sha256=digest, peer_factory=TracedPeer,
            launcher=("strace","-D","-i","-e","trace=sendto","-e","raw=sendto","-o",str(trace)))
    (out / "maps-and-socket.json").write_text(json.dumps(samples, indent=2) + "\n")
    (out / "native-process.json").write_text(json.dumps(dict(machine=os.uname().machine,checks=process),indent=2)+"\n")


def classify(client, rows, trace, lengths):
    # For a PIE the executable segment can start at a different page offset
    # in virtual memory than in the file. Derive both from the pinned ELF.
    phoff, = struct.unpack_from("<Q",client,32)
    size, count = struct.unpack_from("<HH",client,54)
    segments = [struct.unpack_from("<IIQQQQQQ",client,phoff+i*size) for i in range(count)]
    seg, = [s for s in segments if s[0] == 1 and s[1] & 1]
    page = 4096
    if len(rows) != 3 or any(row != rows[0] for row in rows):
        raise ValueError("client mapping or socket changed between inbound flights")
    row = rows[0]
    first,last = [int(s,16) for s in row["map_range"].split("-")]
    aligned = seg[3] // page * page
    if (row["map_offset"] != seg[2] // page * page or last-first !=
            ((seg[3]+seg[5]+page-1)//page*page - aligned) or min(row["pid"],row["inode"]) <= 0):
        raise ValueError("incorrect executable mapping")
    bias = first-aligned
    sites = {0x4f9935:"direct",0x4fcacc:"cancellation-aware"}
    for pc in sites:
        off = pc-seg[3]+seg[2]
        if not seg[3] <= pc < seg[3]+seg[5]-1 or client[off:off+2] != bytes.fromhex("0f05"):
            raise ValueError("different sendto instruction")
    if len(trace) != 9 or trace[-1] != "[????????????????] +++ exited with 0 +++":
        raise ValueError("incomplete main-thread trace")
    observations = []
    for name in ("challenge","first","request","receipt"):
        for part, width in (("header",4),("body",lengths[name])):
            line = trace[len(observations)]
            m = re.fullmatch(r"\[([0-9a-f]+)\] sendto\((0x[0-9a-f]+), 0x[0-9a-f]+, (0x[0-9a-f]+), 0x4000, 0, 0\) = (0x[0-9a-f]+)",line)
            if not m:
                raise ValueError("different sendto operands or failure")
            pc, fd, offered, returned = (int(v,16) for v in m.groups())
            site = pc-2-bias
            if site not in sites or not first <= pc-2 < last:
                raise ValueError("unrecognized sendto site")
            if fd != row["fd"] or offered != width or returned != offered:
                raise ValueError("different descriptor or frame count")
            observations.append(dict(frame=name,part=part,bytes=returned,site=hex(site),path=sites[site]))
    return observations


def replay(verifier, verifier_sha, client, first, second):
    from native_client_session import replay as replay_sessions
    checked = replay_sessions(verifier,verifier_sha,client,first,second)
    binary = client.read_bytes()
    for run, archive in zip(checked["runs"],(first,second)):
        rows = json.loads((archive/"maps-and-socket.json").read_bytes())
        trace = (archive/"client.trace").read_text().splitlines()
        lengths = run["payload_lengths"]
        if lengths["request"] != run["approval"]["offer_receipt"]["max_request_bytes"] + 29:
            raise ValueError("request differs from signed offer capacity")
        run["client_writes"] = classify(binary,rows,trace,lengths)
        wrong_pc = list(trace)
        wrong_pc[4] = "[0000000000000001]" + trace[4].split("]",1)[1]
        for label, altered, inputs in (
                ("unrecognized sendto site",rows,wrong_pc),
                ("different descriptor or frame count", [dict(row,fd=row["fd"]+1) for row in rows], trace),
                ("different descriptor or frame count", rows, trace[:5]+[trace[5].split(" = ")[0]+" = 0x1"]+trace[6:])):
            try:
                classify(binary,altered,inputs,lengths)
            except ValueError as exc:
                if str(exc) != label:
                    raise
            else:
                raise ValueError("surviving dispatch control")
    checked["checker_sha256"][Path(__file__).name] = sha(Path(__file__))
    checked["dispatch_controls_per_run"] = ["changed request PC","different descriptor","short ciphertext return"]
    return checked


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmds = cli.add_subparsers(dest="action", required=True)
    for cmd, args in (("launch", ("bundle","client","out")), ("observe", ("client","policy","port","out")),
                      ("replay", ("verifier","verifier_sha","client","first","second"))):
        sub = cmds.add_parser(cmd)
        for name in args:
            sub.add_argument(name, type={"port":int,"verifier_sha":str}.get(name,Path))
    args = vars(cli.parse_args())
    action = args.pop("action")
    if action == "replay":
        print(json.dumps(replay(**args), indent=2, sort_keys=True))
    else:
        (launch if action == "launch" else observe)(**args)
