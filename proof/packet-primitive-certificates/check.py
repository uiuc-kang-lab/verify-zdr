"""Replay the original signed polynomial, substitutions and conditional certificate examples."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
import examples
import pricing
import strict

HERE=Path(__file__).resolve().parent
PREFIX="proof/packet-primitive-certificates/"

def replay(root,verus):
    with tempfile.TemporaryDirectory(prefix="packet-primitive-certificates-") as d:
        proof=strict.verify(root,Path(d),verus)
    summary,_,_,_=examples.example(root)
    direct={"proof/"+name+"/evidence.json":h for name,h in pricing.PINS.items()}
    direct.update(strict.PINS)
    return {"schema":"packet-primitive-certificates-v1","selected_game_sha256":pricing.GAME,
            "parents_sha256":direct,"strict":proof,"example":summary,
            "scope":{"signed_terms":45,"indexed_original_leaves":38,"blind_integrity_leaves":list(pricing.BLIND),
                "exposed_integrity_leaves":list(pricing.EXPOSED),"guard":"common_source_size_guard",
                "two_orientations_per_claim":True,"charges_first_refusals_once":True,
                "computational_middle_terms":1,"assumptions_and_deployment_established":False,
                "real_primitive_advantage_estimates":None,"deployment_rates":None},
            "inputs_sha256":{PREFIX+n:strict.sha(HERE/n) for n in ("pricing.py","examples.py","strict.py","substitution.rs","check.py","README.md")}}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sources",type=Path,default=HERE.parents[1]);ap.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    ap.add_argument("--write",action="store_true");args=ap.parse_args()
    pricing.need(args.verus is not None,"pass --verus or set ZDR_VERUS")
    result=replay(args.sources.resolve(),args.verus.resolve())
    encoded=json.dumps(result,indent=2,sort_keys=True)+"\n"
    dest=HERE/"evidence.json"
    if args.write:dest.write_text(encoded)
    else:pricing.need(dest.read_text()==encoded,"different receipt")
    print(sha256(encoded.encode()).hexdigest())

if __name__=="__main__":main()
