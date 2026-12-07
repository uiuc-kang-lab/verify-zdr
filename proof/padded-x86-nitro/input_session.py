"""Authenticate two pre-request refusals and replay the paired successful client invocation."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import replay_session as session
from input_refusal import CASES

HERE = session.HERE
POLICY = "65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def transport(wire, journal):
    tcp = session.modules.campaign.session.tcp
    pos = previous = 0
    digest = hashlib.sha256(tcp.DOMAIN)
    rows = iter(journal["calls"])
    def transfer(leg, kind, data, eof=False):
        nonlocal previous
        while data or eof:
            row = next(rows, [])
            check(len(row)==6, "missing socket call")
            name, method, demand, n, before, after = row
            check(name == leg and method == kind and demand == (1 if eof else len(data))
                  and all(type(v) is int for v in row[2:]) and previous <= before <= after < 2**64,
                  "different socket call")
            check(n == 0 if eof else 0 < n <= len(data), "unexpected socket byte count")
            tcp.add_bytes(digest,leg,kind,demand,data[:n],before,after)
            previous = after
            if eof:
                return
            data = data[n:]
    bodies = []
    for i,(lo,hi) in enumerate(session.returns.padded.WIDTHS[:4]):
        header = wire[pos:pos+4]
        n = int.from_bytes(header,"big")
        end = pos+4+n
        check(len(header)==4 and lo<=n<=hi and end<=len(wire),"incomplete handshake")
        src, dst = (tcp.RELAY,tcp.CLIENT) if i%2 else (tcp.CLIENT,tcp.RELAY)
        transfer(src,"recv",header)
        transfer(src,"recv",wire[pos+4:end])
        transfer(dst,"send",wire[pos:end])
        bodies.append(wire[pos+4:end])
        pos=end
    check(pos==len(wire),"trailing request bytes")
    transfer(tcp.CLIENT,"recv",b"",True)
    check(next(rows,None) is None and digest.hexdigest()==journal["calls_and_public_bytes_sha256"],"journal digest")
    return bodies


def refusal(work, case, verifier, pin, extractor, archive=None):
    if archive is None:
        archive = HERE / ("input-"+case)
    read = lambda name: json.loads((archive/name).read_bytes())
    report, run, launch = read("summary.json"), read("result.json"), read("launch.json")
    check((report["case"],run["case"])==(case,case) and report["client_exit"]==1 and report["stdout_bytes"]==0
          and report["diagnostic"]=="nitro-client: request failed\n" and report["ownership_checks"]==["offer","second"]
          and report["request_probe"]==run["request_probe"]=="EOF" and run["relay_exit"]==0 and run["passed"]
          and report["client_sha256"]=="93b738ff78d732609904265deba883e236b424f37d91d3405539d3a8df202780",
          "different client refusal")
    # Execution-block entries are recorded on the trusted client. The public
    # socket log has its own clock and contains only frames and return counts.
    common = ["0x39a89c","0x39a8d4","0x39a8e8","0x39a90c","0x39a91c","0x39a960",
              "0x39a96c","0x39a97c","0x39a994"]
    suffix = (["0x39a9e8","0x3a653c","0x3a6568","0x39a9fc","0x39aac8","0x39aad8"]
              if case == "zero-tokens" else ["0x39a9a4","0x39a9ac","0x39aae0"])
    check(report["input_block_entries"] == common + suffix + ["0x39aae8","0x39aaf0"], "different refusal branch")
    [live]=run["running"]
    term,_=json.JSONDecoder().raw_decode((archive/"cleanup.log").read_text())
    check(run["launch"]==launch and all(live[k]==v for k,v in launch.items()) and live["State"]=="RUNNING"
          and live["Flags"]=="NONE" and run["state_after_request"]==[live] and not run["initial_enclaves"]
          and not run["remaining_enclaves"] and run["initial_small_hugepages"]==run["final_small_hugepages"]
          and term["Terminated"] is True and term["EnclaveID"]==launch["EnclaveID"],"different lifecycle")
    wire=(archive/"public-frames.bin").read_bytes()
    journal=read("socket-returns.json")
    challenge,offer,_,_=transport(wire,journal)
    mutated={**journal,"calls":[*journal["calls"][:-1],[*journal["calls"][-1][:3],1,*journal["calls"][-1][4:]]]}
    try:
        transport(wire,mutated)
    except ValueError as exc:
        check(str(exc)=="unexpected socket byte count","different control failure")
    else:
        raise ValueError("accepted request byte at EOF")
    policy=(archive/"policy.json").read_bytes()
    image=json.loads((HERE/"image-evidence.json").read_bytes())
    check(session.sha(policy)==report["policy_sha256"]==POLICY and all(
        live["Measurements"][k]==json.loads(policy)[k.lower()]==v for k,v in image["pcrs"].items()),"different measurements")
    begin,end=report["offer_observed_at"],report["first_flight_observed_at"]
    check(int(datetime.fromisoformat(run["started_utc"]).timestamp())<=begin<=end<=int(
        datetime.fromisoformat(run["finished_utc"]).timestamp()) and end-begin<=330,"offer time")
    for at in range(begin,end+1):
        session.returns.padded.check_offer(policy,challenge,at,offer,POLICY,pin,verifier)
    packet=work/"offer"
    packet.write_bytes(offer)
    module=subprocess.check_output([extractor,packet]).decode("ascii")
    check(session.modules.launch_key(module,True)==session.modules.launch_key(launch["EnclaveID"],False),"signed launch ID")
    return dict(case=case,challenge_sha256=session.sha(challenge),module_id=module,request_probe="EOF",
                socket_calls=len(journal["calls"]),changed_eof_rejected=True,
                archive_sha256={p.name:session.sha(p.read_bytes()) for p in sorted(archive.iterdir())})


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("verifier_sha256")
    args=cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        decoder=session.observer(work)
        positive=session.replay(work,args.verifier,args.verifier_sha256,decoder,HERE/"driver-session")
        rows=[refusal(work,name,args.verifier,args.verifier_sha256,decoder) for name in CASES]
    keys=[session.modules.launch_key(i["module_id"],True) for i in [positive,*rows]]
    challenge=(HERE/"driver-session/public-frames.bin").read_bytes()[4:36]
    check(len({k[0] for k in keys})==1 and len(set(keys))==3 and
          len({session.sha(challenge),*(r["challenge_sha256"] for r in rows)})==3,"distinct trials")
    print(json.dumps(dict(positive=positive,refusals=rows,sources={name:session.sha((HERE/name).read_bytes())
        for name in ("client_admission.py","input_refusal.py","input_session.py","client-admission-evidence.json")}),
        indent=2,sort_keys=True))


if __name__=="__main__":
    main()
