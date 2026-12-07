"""Compare the signed module ID in each historical campaign offer with its Nitro launch."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import issuance
from issuance import HERE

V2 = HERE.parent/"v2-arm64"
sys.path.insert(0,str(V2))
import check_two_token_campaign as campaign

DRIVER = """
extern crate std;
fn main() {
    let bytes = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let offer = offer::decode(&bytes).unwrap();
    let envelope = attestation_parser::decode(offer.evidence).unwrap();
    let module = attestation_document::module_id::extract(envelope.payload).unwrap();
    std::io::Write::write_all(&mut std::io::stdout(), module).unwrap();
}
"""


def launch_key(value, signed):
    # NSM serializes the enclave component at full width. The observed CLI
    # strips leading zeroes. Require the precise spelling in each input.
    pattern = r"(i-[0-9a-f]{17})-enc([0-9a-f]{16})" if signed else r"(i-[0-9a-f]{17})-enc(0|[1-9a-f][0-9a-f]{0,15})"
    match = re.fullmatch(pattern, value)
    if not match:
        raise ValueError("unexpected launch or signed identifier format")
    return match[1], int(match[2],16)


def check(work, directory, verifier, policy, emulator):
    entry,_ = issuance.stage(work)
    with entry.open("a") as f:
        f.write(DRIVER)
    tool = Path(os.environ["ZDR_VERUS"])
    observer = work/"module-observer"
    subprocess.run([tool,"--crate-type","bin","--crate-name","module_observer","--compile",
                    "--no-cheating","--num-threads","4","--rlimit","60","--triggers-mode","silent",
                    "-o",observer,entry], cwd=work, check=True, stdout=sys.stderr.buffer)
    local = campaign.local
    local.pin(verifier,local.VERIFIER)
    local.pin(policy,local.POLICY)
    verified = local.executable(verifier,emulator,work)
    receipt = campaign.replay(directory,verified,policy)
    if receipt != json.loads((V2/"two-token-campaign-evidence.json").read_bytes()):
        raise ValueError("different historical campaign")
    rows = []
    launches = []
    signed = []
    for slot in receipt["slots"]:
        path = directory/f"prospective-{slot['slot']}"
        launch = json.loads((path/"launch.json").read_bytes())
        if launch != json.loads((path/"result.json").read_bytes())["launch"]:
            raise ValueError("launch differs from the pinned report")
        session = json.loads((path/"session.json").read_bytes())
        offer = bytes.fromhex(session["payloads"]["offer"])
        artifact = work/"offer.bin"
        artifact.write_bytes(offer)
        module = subprocess.check_output([observer,artifact]).decode("ascii")
        launches.append(launch_key(launch["EnclaveID"],False))
        signed.append(launch_key(module,True))
        rows.append(dict(slot=slot["slot"], signed_module_id=module, launch_id=launch["EnclaveID"],
                         offer_sha256=local.sha(offer),session_sha256=slot["session_sha256"]))
    matches = [[a==b for b in launches] for a in signed]
    if len(rows)!=3 or any(v!=(i==j) for i,row in enumerate(matches) for j,v in enumerate(row)):
        raise ValueError("signed identifier did not uniquely select its observed launch")
    return dict(rows=rows,matches=matches,verifier_sha256=local.VERIFIER,policy_sha256=local.POLICY,
                inputs_sha256={p.name:local.sha(p.read_bytes()) for p in
                               [Path(__file__),HERE/"module_id.rs",HERE/"issuance.py",V2/"two-token-campaign-evidence.json"]})


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("verifier",type=Path)
    parser.add_argument("policy",type=Path)
    parser.add_argument("--emulator")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.directory.resolve(),args.verifier.resolve(),
                               args.policy.resolve(),args.emulator),indent=2,sort_keys=True))
