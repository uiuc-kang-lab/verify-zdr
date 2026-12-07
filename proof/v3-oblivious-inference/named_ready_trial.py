"""Replay the single registered named refused qualification of the cooperative caller."""
import argparse
import json
from pathlib import Path

from blind_opening_trials import verify as trials
from host_task_lifecycle import require

ARCHIVE = Path(__file__).with_name("caller-ready-refused-fixture")


def verify(root,offer,service,completion, *, caller_stage=None,caller_elf=None):
    require(json.loads((root/"attempts.json").read_bytes())==[dict(id="01",path="01")],
            "different named trial registration")
    report=trials(root,offer,service,completion,caller_stage=caller_stage,caller_elf=caller_elf,
                  caller_ready=True,named_fixture="refused")
    report["selection"]="single named refused fixture"
    if root.resolve()==ARCHIVE.resolve():
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "named refused archive differs from replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--caller-stage",type=Path)
    cli.add_argument("--caller-elf",type=Path)
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
