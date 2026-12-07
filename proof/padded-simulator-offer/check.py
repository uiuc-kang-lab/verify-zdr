"""Verify the public offer generator, partial reads and real addressed issuer."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SCHEDULE = PROOF / "padded-joint-schedule"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    spec = importlib.util.spec_from_file_location(path.parent.name.replace("-", "_") + "_stage", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def stage_provider(src):
    profile=PROOF/"padded-profile-binding/stage.py"
    preimage=ROOT/"tee/boundary/src/preimage.rs"
    server=ROOT/"tee/boundary/src/server.rs"
    candidate=PROOF/"padded-arm64/service.in"
    inputs = [profile,preimage,server,candidate,HERE/"provider.rs",PROOF/"padded-service-handshake/evidence.json"]
    (src/"preimage.rs").write_text(load(profile).stage_preimage(preimage.read_text()))
    shutil.copyfile(server,src/"server.rs")
    raw=candidate.read_text().split("    let started=",1)[1].split("    effects::write_frame",1)[0]
    original="""confined_boundary::server::start(&mut primitives,&nonce,&deployment,q,r).ok_or_else(protocol_error)?;
    let mut offer=vec![0;started.offer_length()];
    if !started.encode(&mut offer) {return Err(protocol_error());}
"""
    if raw!=original:raise ValueError("candidate issuance changed")
    body="    let started="+raw.replace("confined_boundary::server::start(&mut primitives,&nonce,&deployment,q,r).ok_or_else(protocol_error)?",
            "server::start(p,nonce,deployment,q,r)?").replace("return Err(protocol_error());","return None;")
    templ=(HERE/"provider.rs").read_text()
    (src/"provider.rs").write_text(templ.replace("    // PADDED_SERVICE_ISSUE",body))
    return inputs


def check(exports, cache, work, focus=False):
    evidence = [PROOF / d / "evidence.json" for d in ("padded-roster-v2", "padded-roster-delivery")]
    if not focus:
        evidence += [SCHEDULE / "network-ideal-evidence.json", PROOF / "padded-addressed-offer/evidence.json"]
    for path in evidence:
        for name, pin in json.loads(path.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / name) != pin:
                raise ValueError(name)
    parent = PROOF / "padded-worker-population/evidence.json"
    deps, inputs, files = load(SCHEDULE / "check.py").stage(exports, cache, work)
    src = work / "src"
    lib = src / "lib.rs"
    game = PROOF / "ideal-attestation/joint_game.rs"
    env = PROOF / "ideal-attestation/joint_environment.rs"
    text = lib.read_text()
    if text.count(str(env)) != 1:
        raise ValueError("joint kernel module")
    lib.write_text(text.replace(str(env), str(game)))
    inputs += [game, PROOF / "ideal-attestation/joint_routing.rs", parent, *evidence,
               SCHEDULE / "application.rs", Path(__file__).resolve()]
    with lib.open("a") as sink:
        sink.write("pub mod application;pub mod ideal;pub mod forward;pub mod network_ideal;\n")
    shutil.copyfile(SCHEDULE / "application.rs", src / "application.rs")
    for name in ["ideal.rs","network_ideal.rs"]:
        shutil.copyfile(SCHEDULE/name,src/name)
        inputs.append(SCHEDULE/name)
    port=PROOF/"shared-responder-v2/forward.rs"
    shutil.copyfile(port,src/"forward.rs")
    inputs.append(port)
    for source,module in [("offer.rs","offer_buffer"),("relay.rs","offer_relay")]:
        shutil.copyfile(HERE/source,src/(module+".rs"))
        with lib.open("a") as f:f.write("pub mod "+module+";\n")
        inputs.append(HERE/source)
    lock=PROOF/"shared-responder-v2/late-private-qualified-exports.json"
    inputs.append(lock)
    for crate in ["query_driver","issued_inputs","issued_outputs","wire_origin","application_frame"]:
        for name,flag in [(crate+".vir","--import"),("lib"+crate+".rlib","--extern")]:
            path=exports/name
            if sha(path)!=json.loads(lock.read_bytes())[name]:raise ValueError(name)
            deps.extend([flag,f"{crate}={path}"])
            files[path]=sha(path)
    inputs += stage_provider(src)
    with lib.open("a") as f:
        f.write("extern crate alloc;pub use confined_boundary::{offer,policy,same_digest,handshake,composition};pub mod preimage;pub mod server;pub mod provider;\n")
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolpins = json.loads((PROOF / "ideal-attestation/joint_game_evidence.json").read_bytes())["tools_sha256"]
    if any(sha(verus.parent / name) != pin for name, pin in toolpins.items()):
        raise ValueError("verifier")
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40", "--triggers-mode", "silent", *deps]
    opts = ["--verify-only-module", "offer_buffer", "--verify-only-module", "offer_relay", "--verify-only-module", "provider"] if focus else ["--no-cheating", "--compile"]
    good = subprocess.run([*flags, *opts, lib], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    result = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not result:
        raise ValueError(good.stdout[-5000:])
    if focus:
        return int(result[1])
    changes = [
        ("issue_on_other_nonce","provider","fresh","let started=server::start(p,nonce,","let started=server::start(p,&[0;32],"),
        ("ignore_challenge_echo","offer_buffer","wrong_target","s==t && k==echo && offer::valid(b)","s==t && offer::valid(b)"),
        ("substitute_advertised_offer","offer_relay","issue_fresh","Some((context,Answer::Ready(advertised)))","Some((context,Answer::Ready(Vec::new())))"),
        ("cross_socket_read","offer_buffer","read_slot","match slot(m.1,q.address)","match slot(m.1,0)"),
        ("reuse_first_bytes","offer_buffer","read_slot","b.skip(m.0.cursors[i].offset as int)","b"),
        ("change_wire_challenge","offer_relay","issue","let result=r.issue(k);","let result=r.issue([0;32]);"),
    ]
    for label,module,function,old,new in changes:
        target=src/(module+".rs");original=target.read_text()
        if original.count(old)!=1:raise ValueError(label)
        target.write_text(original.replace(old,new))
        bad=subprocess.run([*flags,"--verify-only-module",module,"--verify-function",function,lib],
                           cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=150)
        if (bad.returncode!=1 or not re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)",bad.stdout,re.M)
                or re.search(r"error\[E|timed out|resource limit|internal error",bad.stdout,re.I)):
            raise ValueError(label+"\n"+bad.stdout[-4000:])
        target.write_text(original)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()) or any(sha(p) != pin for p, pin in files.items()):
        raise ValueError("inputs changed")
    return {"verified": {"offer_buffer_and_relay_graph": int(result[1]),
                         "imported_roster": json.loads(parent.read_bytes())["verified"]},
            "rejected_changes": [x[0] for x in changes], "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp), "--focus" in sys.argv), indent=2, sort_keys=True))
