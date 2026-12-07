"""Run the verified V2 prefix checker on every return of all archived paired workers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import audit_interruptions as audit
import check_returned_prefix as parent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CAPTURES = HERE / "interrupted-sessions"


def batch_rows(path, worker):
    calls = json.loads((path / "socket-returns.json").read_bytes())["calls"]
    phase_numbers = []
    for phase, returned in enumerate(worker["phase_returns"]):
        for name in ("recv_header_counts", "recv_payload_counts", "send_counts"):
            phase_numbers.extend([phase] * len(returned[name]))
    phase_numbers.append(7)
    return [[phase, (audit.TCP, audit.VSOCK).index(leg), ("recv", "send").index(verb), demand, count]
            for phase, (leg, verb, demand, count, _, _) in zip(phase_numbers, calls, strict=True)]


def project(work, rebuilt, verifier, verifier_pin):
    reference_path = HERE / "returned-prefix-evidence.json"
    reference = json.loads(reference_path.read_bytes())
    if any(rebuilt[key] != value for key, value in reference.items() if key != "exports_sha256"):
        raise ValueError("fresh formal inputs, proof results, healthy replay, controls or verifier differ")
    # The fresh exports are linked below. Their metadata can encode the temporary build path.
    audited_path = HERE / "interruption-audit.json"
    checked = audit.audit(CAPTURES, verifier, verifier_pin)
    if checked != json.loads(audited_path.read_bytes()):
        raise ValueError("hardware evidence differs from the independently recorded audit")
    toolkit = Path(os.environ.get("ZDR_VERUS_TOOLS", Path(os.environ["ZDR_VERUS"]).parent))
    rustc = subprocess.check_output(["rustup", "which", "rustc"], text=True).strip()
    flags = [flag for directory in (toolkit, work/"boundary", work)
             for flag in ("-L", f"dependency={directory}")]
    binary = work / "interrupted-project"
    driver = HERE / "interrupted_prefix_replay.rs"
    subprocess.run([rustc,"--edition=2021",*flags,"--extern",f"vstd={toolkit}/libvstd.rlib",
                    "--extern",f"successor_prefix={work}/libsuccessor_prefix.rlib",driver,"-o",binary],check=True)

    def invoke(path, rows, accepted, cutoff, rejected=None):
        journal = work / "actual-cuts.tsv"
        journal.write_text("".join(" ".join(map(str,row))+"\n" for row in rows))
        proc = subprocess.run([binary,path,journal,accepted,str(cutoff)],capture_output=True,text=True)
        if rejected is not None:
            if proc.returncode!=1 or proc.stderr.strip()!=rejected:
                raise ValueError("incorrect native control result: "+repr(proc))
            return
        proc.check_returncode()
        return list(map(int,proc.stdout.split()))

    results = []
    for pair in checked["pairs"]:
        for worker in pair["workers"]:
            role = worker["role"]
            path = CAPTURES / str(pair["cut"]) / f"worker-{role}"
            rows = batch_rows(path,worker)
            accepted = path / "client-response-prefix.bin"
            count = worker["accepted_client_tcp_prefix_bytes"]
            calls, ih, ib, oh, ob, receipt_in, receipt_out, *streams = invoke(path,rows,accepted,count)
            receipt = 0 if worker["interrupted"] else 36
            if (calls, ih,ib,oh,ob,receipt_in,receipt_out)!=(len(rows),4,61470,min(4,count),max(count-4,0),receipt,receipt):
                raise ValueError("unexpected typed response or receipt prefix")
            if streams != [sum(n for _,l,v,_,n in rows if 2*l+v==k) for k in range(4)]:
                raise ValueError("native stream cursors differ from observed returns")
            control = []
            if worker["interrupted"]:
                corrupted = bytearray(accepted.read_bytes())
                corrupted[-1] ^= 1
                bad = work / "altered-accepted.bin"
                bad.write_bytes(corrupted)
                invoke(path,rows,bad,count,"fragment differs from projected V2 frame")
                invoke(path,rows[:-1]+[[6,0,0,4,4]]+rows[-1:],accepted,count,"unexpected phase, socket or direction")
                invoke(path,rows[:-1],accepted,count,"missing final client EOF")
                control = ["altered accepted prefix","inserted receipt return","missing final client EOF"]
            results.append({"pair_cut":pair["cut"],"worker":role,"interrupted":worker["interrupted"],
                            "native_calls_including_eof":calls,"response_ingress":{"header":ih,"payload":ib},
                            "response_egress":{"header":oh,"payload":ob},"receipt_ingress":receipt_in,
                            "receipt_egress":receipt_out,"streams":{"client_recv":streams[0],"client_send":streams[1],
                            "guest_recv":streams[2],"guest_send":streams[3]},"final_client_eof":True,"rejected":control})
    paths = [Path(__file__).resolve(), driver, reference_path, audited_path]
    return {"proof_counts":rebuilt["verified"],"strict_flags":rebuilt["strict_flags"],
            "pins_sha256":{str(p.relative_to(ROOT)):parent.sha(p) for p in paths},
            "projection_source_sha256":parent.sha(parent.PROJECTOR),
            "returned_prefix_source_sha256":parent.sha(HERE/"returned_prefix.rs"),"runs":results}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier",type=Path)
    parser.add_argument("expected_verifier_sha256")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="paired-returned-prefix-") as tmp:
        work=Path(tmp)
        print(json.dumps(project(work,parent.verify(work),args.verifier,args.expected_verifier_sha256),indent=2,sort_keys=True))
