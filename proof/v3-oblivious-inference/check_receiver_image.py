"""Bind the V3 receiver epochs to the inspected x86 EIF and audited boot profile."""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

from addressed_reference import WEIGHTS
from check_separate_deadlines import SERVICE, check as check_service
from check_trusted_mailbox_epoch import signed_epoch
from development_profiles import PROFILES, SEPARATE_DEADLINES_POLICY

HERE = Path(__file__).resolve().parent
X86 = HERE.parent/"padded-x86-nitro"
ROOT = HERE.parents[1]


def record(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}


def match_launch(module, report, pcrs, launch_key):
    expected = report["launch"]
    live, = report["running"]
    if (not all(live.get(k)==v for k,v in expected.items())
            or live["Flags"]!="NONE" or live["State"]!="RUNNING"
            or report["initial_enclaves"] or any(live["Measurements"][k]!=v for k,v in pcrs.items())
            or launch_key(module,True)!=launch_key(expected["EnclaveID"],False)):
        raise ValueError("signed module or measurements differ from the recorded launch")


def check(image, description, prior, service, verifier, fixture="receiver-owner"):
    # Both the service's guarded deadlines and the measured payload refer to this ELF.
    with redirect_stdout(sys.stderr):
        check_service(prior,service)
    boot = json.loads((X86/"bootstrap-evidence.json").read_bytes())
    for name,digest in boot["sources_sha256"].items():
        if record((ROOT/name).read_bytes())["sha256"]!=digest:
            raise ValueError("different source for the bootstrap audit: "+name)
    sys.path.append(str(X86))
    from replay_image import replay
    folders = [HERE/f"{fixture}-accepted-{role}-fixture" for role in ("genuine","cover")]
    policy = json.loads((folders[0]/"policy.json").read_bytes())
    manifest = policy["manifest"]
    if manifest["executable_sha256"]!=SERVICE or manifest["model_sha256"]!=WEIGHTS:
        raise ValueError("different split-deadline service or Qwen weights")
    payloads = {"image/service":{"bytes":service.stat().st_size,"sha256":SERVICE},
                "image/model.bf16":{"bytes":manifest["model_bytes"],"sha256":WEIGHTS},
                "image/deployment.json":record((json.dumps(manifest,indent=2)+"\n").encode()),
                "image/MODEL-LICENSE":record((ROOT/"models/LICENSE-QWEN").read_bytes())}
    measured = replay(image,json.loads(description.read_bytes()),payloads,boot["bootstrap"])
    expected_image, = {p.image for p in PROFILES if p.policy==SEPARATE_DEADLINES_POLICY}
    if (measured["image_sha256"]!=expected_image or measured["customer_files"]["env"]!=record(b"")
            or any(policy[k.lower()]!=v for k,v in measured["pcrs"].items())):
        raise ValueError("image differs from the V3 receiver policy")
    legacy = runpy.run_path(str(X86/"replay_session.py"))
    launch_key = legacy["modules"].launch_key
    launches, modules = [], []
    epochs = {}
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        extractor = legacy["observer"](work)
        for role,folder in zip(("genuine","cover"),folders):
            frames = signed_epoch(folder,verifier)
            offer = work/"offer.bin"
            offer.write_bytes(frames["offer"])
            module = subprocess.check_output([extractor,offer]).decode("ascii")
            report = json.loads((folder/"result.json").read_bytes())
            match_launch(module,report,measured["pcrs"],launch_key)
            launches.append(report)
            modules.append(module)
            epochs[role] = dict(offer_sha256=record(frames["offer"])["sha256"],
                                signed_module=module,launch_id=report["launch"]["EnclaveID"])
    if modules[0]==modules[1]:
        raise ValueError("expected distinct signed epochs")
    for module,other in zip(modules,reversed(launches)):
        try:
            match_launch(module,other,measured["pcrs"],launch_key)
        except ValueError:
            continue
        raise ValueError("accepted the other role's valid module for this launch")
    print(json.dumps(dict(image=measured,bootstrap=boot["bootstrap"],
                          controller=boot["controller"],epochs=epochs),indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","description","prior_service","service","offer_verifier"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--fixture", choices=("receiver-owner","fixed-report"), default="receiver-owner")
    args=parser.parse_args()
    check(args.image,args.description,args.prior_service,args.service,args.offer_verifier,args.fixture)
