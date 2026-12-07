"""Replay public launches/reads and private delivery on live enrolled TCP peers."""
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE.parent
spec = importlib.util.spec_from_file_location("workers_fixture", PROOF / "padded-two-starts/native.py")
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


def peer(source):
    # Keep the original enrolment, locally signed offers, policy and Noise instances.
    start = source.index("fn connection(")
    end = source.index("\nstruct Echo(", start)
    connect = source[start:end]
    connect = fixture.pooled.formal.once(connect, "mode:Mode,stats:Arc<Mutex<Labels>>", "stats:Arc<Shared>")
    connect = fixture.pooled.formal.once(connect, "Wire::new(server,false,mode,server_stats)", "Wire::new(server,false,server_stats)")
    connect = fixture.pooled.formal.once(connect, "Wire::new(client,true,mode,stats)", "Wire::new(client,true,stats)")
    imports = source[:source.index("#[derive(Clone,Copy,Debug)]")]
    return imports + connect + (HERE / "replay.rs").read_text()


def audit(capture):
    streams = capture["stream_audit"]
    public = capture["public_log"]
    private = capture["private_deliveries"]
    if [item["recipient"] for item in private] != [1, 0]:
        raise ValueError("private recipient order")
    for worker, stream in enumerate(streams):
        if "frames_hex" in stream:
            frames = [bytes.fromhex(x) for x in stream.pop("frames_hex")]
            stream["frames_base64"] = [base64.b64encode(x).decode("ascii") for x in frames]
        else:
            frames = [base64.b64decode(x, validate=True) for x in stream["frames_base64"]]
        if (stream["worker"] != worker or len(frames) != 5 or
            [len(f) for f in frames[1:]] != [52, 52, 16425, 61474] or
            any(int.from_bytes(f[:4], "big") != len(f)-4 for f in frames) or
            stream["phase_sha256"] != [hashlib.sha256(f).hexdigest() for f in frames]):
            raise ValueError("wrong framed stream")
        expected = f"approved private result {worker}"
        row = next(r for r in private if r["recipient"] == worker)
        private_bytes = bytes([2]) + bytes(9) + expected.encode()
        if (row["context"],row["attempt"],row["result"],row["record_sha256"]) != (
            71+worker,13+worker,expected,hashlib.sha256(private_bytes).hexdigest()):
            raise ValueError("wrong private record")
        receipt = bytes.fromhex(next(row["receipt_hex"] for row in public if row["op"] == "receive" and row["worker"] == worker))
        if receipt != (32).to_bytes(4, "big") + hashlib.sha256(frames[4][4:]).digest():
            raise ValueError("wrong response digest")
        pos = [0] * 5
        phase = 0
        for row in public:
            if row["worker"] != worker:
                continue
            if row["op"] == "read":
                offset = pos[phase]
                if row["phase"] != phase or row["offset"] != offset:
                    raise ValueError("wrong cursor")
                data = frames[phase][offset:offset + row["budget"]]
                if (row["received"] != len(data) or row["short"] != (len(data) < row["budget"])
                    or row["sha256"] != hashlib.sha256(data).hexdigest()
                    or ("bytes_hex" in row and row["bytes_hex"] != data.hex())):
                    raise ValueError("wrong returned prefix")
                pos[phase] += len(data)
                phase += int(row["short"])
            if row["op"] == "confirm" and (row["receipt_hex"] != receipt.hex() or not row["confirmed"]):
                raise ValueError("wrong service receipt")
        if phase != 5 or any(n != len(f) for n, f in zip(pos, frames)):
            raise ValueError("incomplete public stream")
        client = bytes.fromhex(stream["challenge_hex"]) + frames[1] + frames[3] + receipt
        service = frames[0] + frames[2] + frames[4]
        if (stream["client_stream_sha256"],stream["service_stream_sha256"]) != (
            hashlib.sha256(client).hexdigest(),hashlib.sha256(service).hexdigest()):
            raise ValueError("stream hash mismatch")
    a = base64.b64decode(streams[0]["frames_base64"][3], validate=True)
    b_launch = next(row for row in public if row["op"] == "launch" and row["worker"] == 1)
    if b_launch["prior_bytes"] != 11 or b_launch["prior_sha256"] != hashlib.sha256(a[:11]).hexdigest():
        raise ValueError("wrong second launch input")
    width = 3 + (a[10] & 3)
    actual = [(r["op"],r["worker"],r.get("phase"),r.get("budget")) for r in public]
    def handshake(i):
        return [("read",i,0,16565),("read",i,1,53),("read",i,2,53)]
    schedule = [("launch",0,None,None),*handshake(0),("read",0,3,11),("launch",1,None,None),*handshake(1),
                ("read",1,3,width),("read",0,3,16414),("read",1,3,16425),("read",0,3,1),
                ("read",1,4,17),("read",0,4,19),("read",1,4,61457),("read",0,4,61474),("read",1,4,1),
                ("receive",1,None,None),("receive",0,None,None),("confirm",0,None,None),("confirm",1,None,None)]
    if actual != schedule or public[-2]["signal"] != (ord(private[0]["result"][-1]) & 1):
        raise ValueError("wrong live schedule")
    return capture


def check(work):
    report = work / "joint-trace.json"
    files = [HERE/"replay.py", HERE/"replay.rs", PROOF/"padded-socket-completion/completion.rs",
             PROOF/"padded-worker-population/routing.rs", ROOT/"tee/nitro/src/protocol.rs", ROOT/"tee/Cargo.lock"]
    for name in ("padded-socket-completion", "padded-private-return"):
        receipt = PROOF / name / "native-evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if hashlib.sha256((ROOT/path).read_bytes()).hexdigest() != pin:
                raise ValueError(path)
        files.append(receipt)
    with patch.dict(os.environ, {"FV_JOINT_TRACE":str(report)}):
        result = fixture.run(work, "live_joint_schedule", peer, [
            "2 live enrolled clients, addressed request/response fragments, 2 distinct private results, 2 confirmed ciphertext receipts"
        ], files)
    result["capture"] = audit(json.loads(report.read_bytes()))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-capture", type=Path, help="verify a saved trace without building the application")
    args = parser.parse_args()
    if args.check_capture:
        record = json.loads(args.check_capture.read_bytes())
        for filename, pin in record["inputs_sha256"].items():
            if hashlib.sha256((ROOT/filename).read_bytes()).hexdigest() != pin:
                raise ValueError(filename)
        audit(record["capture"])
        print("verified 22 public actions, both private records and both ciphertext receipts")
    else:
        with tempfile.TemporaryDirectory() as tmp:
            print(json.dumps(check(Path(tmp)), sort_keys=True, indent=2))
