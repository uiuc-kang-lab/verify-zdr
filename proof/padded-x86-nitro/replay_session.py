"""Recheck the captured padded TCP session, signed evidence, and observed launch."""
import argparse
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"padded-packaged-offer"))
import module_campaign as modules
sys.path.insert(0,str(HERE.parent/"padded-successor-nitro"))
import replay_returns as returns


def sha(data):
    return hashlib.sha256(data).hexdigest()


def observer(work):
    entry,_=modules.issuance.stage(work)
    with entry.open("a") as f:
        f.write(modules.DRIVER)
    exe=work/"module-observer"
    subprocess.run([os.environ["ZDR_VERUS"],"--crate-type","bin","--crate-name","module_observer","--compile",
                    "--no-cheating","--num-threads","4","--rlimit","60","--triggers-mode","silent",
                    "-o",exe,entry],cwd=work,check=True,stdout=sys.stderr.buffer)
    return exe


ARM_CLIENT_SHA256 = "93b738ff78d732609904265deba883e236b424f37d91d3405539d3a8df202780"


def replay(work,verifier,pin,extract,archive=HERE/"session", *, client_sha256=ARM_CLIENT_SHA256):
    summary=json.loads((archive/"summary.json").read_bytes())
    launch=json.loads((archive/"launch.json").read_bytes())
    run=json.loads((archive/"result.json").read_bytes())
    policy=(archive/"policy.json").read_bytes()
    image=json.loads((HERE/"image-evidence.json").read_bytes())
    wire=(archive/"public-frames.bin").read_bytes()
    frames=returns.frames(wire)
    bodies=[bytes.fromhex(f["wire_hex"])[4:] for f in frames]
    lengths=returns.padded.check_frames(wire,bodies[0],bodies[1])
    trace=modules.campaign.session.tcp.replay(json.loads((archive/"socket-returns.json").read_bytes()),frames)
    if (summary["observed_payload_bytes"]!=lengths or not summary["receipt_matches_observed_response"]
            or summary["ownership_checks"]!=["offer","second","response"] or summary["client_exit"]!=0
            or summary["answer"]!="Hello!" or (summary["prompt"],summary["token_limit"])!=("hello",2)
            or summary["client_sha256"]!=client_sha256):
        raise ValueError("different measured client or result")
    [live]=run["running"]
    if (run["launch"]!=launch or not all(live[k]==v for k,v in launch.items()) or live["Flags"]!="NONE"
            or live["State"]!="RUNNING" or run["initial_enclaves"] or run["remaining_enclaves"]
            or run["final_small_hugepages"]!=run["initial_small_hugepages"]
            or not run["passed"] or run["relay_exit"] or run["answer"]!=summary["answer"]):
        raise ValueError("different launch or incomplete cleanup")
    p=json.loads(policy)
    if p["manifest"]["executable_sha256"]!=image["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    for k,v in image["pcrs"].items():
        if p[k.lower()]!=v or live["Measurements"][k]!=v:
            raise ValueError("different running measurements")
    begin,end=summary["offer_observed_at"],summary["first_flight_observed_at"]
    if not int(datetime.fromisoformat(run["started_utc"]).timestamp())<=begin<=end<=int(datetime.fromisoformat(run["finished_utc"]).timestamp()) or end-begin>330:
        raise ValueError("verification time outside launch bracket")
    for at in range(begin,end+1):
        approval=returns.padded.check_offer(policy,bodies[0],at,bodies[1],summary["policy_sha256"],pin,verifier)
    try:
        returns.padded.check_offer(policy,bytes([bodies[0][0]^1])+bodies[0][1:],begin,bodies[1],summary["policy_sha256"],pin,verifier)
    except ValueError as exc:
        if str(exc)!="Nitro offer verifier rejected the offer":
            raise
    else:
        raise ValueError("accepted changed challenge")
    offer=work/"offer.bin"
    offer.write_bytes(bodies[1])
    module=subprocess.check_output([extract,offer]).decode("ascii")
    key=modules.launch_key(module,True)
    if key!=modules.launch_key(launch["EnclaveID"],False):
        raise ValueError("signed module ID differs from live launch")
    controls=json.loads((modules.HERE/"module-campaign.json").read_bytes())
    if any(key==modules.launch_key(r["launch_id"],False) for r in controls["rows"]):
        raise ValueError("unexpected match with earlier launch")
    return dict(module_id=module,launch_id=launch["EnclaveID"],cid=launch["EnclaveCID"],
                launch_measurements=image["pcrs"],image_sha256=image["image_sha256"],accepted_window=[begin,end],
                captured_bytes=len(wire),public_capture_sha256=sha(wire),payload_lengths=lengths,
                tcp_returns=trace["total_calls"],answer=summary["answer"],approval=approval,
                different_launches_rejected=len(controls["rows"]),changed_challenge_rejected=True,
                archive_sha256={p.name:sha(p.read_bytes()) for p in sorted(archive.iterdir())})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier",type=Path)
    parser.add_argument("expected_verifier_sha256")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        print(json.dumps(replay(work,args.verifier,args.expected_verifier_sha256,observer(work)),indent=2,sort_keys=True))
