"""Join the selected ARM64 provider correspondence to the original finite weighted selector."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def check(exports,work,focus):
    sampler=PROOF/"padded-trial-sampler"
    assets=[]
    for name in ["padded-entropy-provider/evidence.json","padded-trial-sampler/evidence.json","client-entropy/sampling-evidence.json"]:
        receipt=PROOF/name
        row=json.loads(receipt.read_bytes())
        for path,h in row.get("inputs_sha256",{}).items():
            if sha(ROOT/path)!=h:raise ValueError(path)
        assets.append(receipt)
    provider=json.loads(assets[0].read_bytes())
    for name,record in provider["artifacts"].items():
        binary=ROOT/"target/padded-arm64"/name
        if binary.stat().st_size!=record["bytes"] or sha(binary)!=record["sha256"]:raise ValueError(binary)
    manifest=PROOF/"padded-roster-v2/roster-exports.json"
    for filename,h in json.loads(manifest.read_bytes())["exports"].items():
        if "confined_boundary" in filename and sha(exports/filename)!=h:raise ValueError(filename)
    # Copy the checked sampler's intact generic definitions. The discarded
    # application specializations depend on an unrelated schedule graph.
    original=(sampler/"sampler.rs").read_text()
    def cut(a,b):return original[original.index(a):original.index(b)]
    kernel="use vstd::prelude::*; use crate::{application as a,joint as g}; use g::shared_bit as b; verus!{\n"
    kernel+=cut("pub open spec fn mass","pub open spec fn trials")+cut("pub open spec fn refusals","pub proof fn application")+cut("pub open spec fn extend","proof fn add_test")+"}\n"
    (work/"sampler.rs").write_text(kernel)
    joint=PROOF/"ideal-attestation/joint_game.rs"
    app=PROOF/"padded-joint-schedule/application.rs"
    law,=[line for line in app.read_text().splitlines() if line.startswith("pub type Law<X>")]
    (work/"lib.rs").write_text('pub use confined_boundary::{challenge_sampling,noise_encoding};\n'
        f'#[path={json.dumps(str(joint))}] pub mod joint;\n'
        'pub mod application {use vstd::prelude::*;verus!{'+law+'}}\npub mod sampler;pub mod wide; pub mod linux; pub mod rank;\n')
    for src,name in [(sampler/"wide.rs","wide.rs"),(PROOF/"client-entropy/sampling.rs","linux.rs"),(HERE/"rank.rs","rank.rs")]:
        shutil.copyfile(src,work/name)
    assets += [manifest,sampler/"sampler.rs",sampler/"wide.rs",joint,app,PROOF/"client-entropy/sampling.rs",
        PROOF/"ideal-attestation/joint_environment.rs",PROOF/"ideal-attestation/joint_routing.rs",ROOT/"tee/boundary/src/finite_oracle.rs",
        HERE/"rank.rs",HERE/"check.py"]
    pins={str(p.relative_to(ROOT)):sha(p) for p in assets}
    verifier=Path(os.environ["ZDR_VERUS"]).resolve()
    tools=json.loads((PROOF/"padded-packet-submission/evidence.json").read_bytes())["tools_sha256"]
    for n,h in tools.items():
        if sha(verifier.parent/n)!=h:raise ValueError(n)
    def verify(flags):
        return subprocess.run([verifier,"--edition=2021","--crate-type","lib","--num-threads","1","--rlimit","35",
            "--triggers-mode","silent","-L",f"dependency={exports}","--extern",f"confined_boundary={exports}/libconfined_boundary.rlib",
            "--import",f"confined_boundary={exports}/confined_boundary.vir",*flags,work/"lib.rs"],cwd=work,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=360)
    good=verify(["--verify-only-module","rank"] if focus else ["--no-cheating","--compile"])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout[-6500:])
    if focus:return int(count[1])
    file=work/"rank.rs";source=file.read_text()
    controls=[("use_big_endian_rank","permute","->Seq<u8>{rev(f::bytes(j,width))}","->Seq<u8>{f::bytes(j,width)}"),
              ("repeat_first_failure","attempt_law","None=>stop((j-sampler::mass(l)) as nat)","None=>stop(0)"),
              ("reuse_device_surplus","device_forward","wide::value(nsm::selected(extra,tape))==j","wide::value(tape)==j")]
    for name,fn,a,b in controls:
        if source.count(a)!=1:raise ValueError(name)
        file.write_text(source.replace(a,b));bad=verify(["--verify-only-module","rank","--verify-function",fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(name+bad.stdout[-4000:])
        file.write_text(source)
    if any(sha(ROOT/k)!=v for k,v in pins.items()):raise ValueError("source changed")
    return dict(verified=int(count[1]),rejected_changes=[r[0] for r in controls],inputs_sha256=pins,artifacts=provider["artifacts"])


if __name__=="__main__":
    cli=argparse.ArgumentParser();cli.add_argument("exports",type=Path);cli.add_argument("--focus",action="store_true");a=cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:print(json.dumps(check(a.exports.resolve(),Path(tmp),a.focus),indent=2,sort_keys=True))
