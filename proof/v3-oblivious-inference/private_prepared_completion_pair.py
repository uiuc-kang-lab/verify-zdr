"""Recheck both signed actions, the prepared launcher ancestry and the fixed-size ingress."""
import argparse
import json
from pathlib import Path

from prepared_completion_caller import PROFILE
from private_fixed_completion_pair import verify as fixed_pair
from private_ingress_hardware import IMAGE


ARCHIVE = Path(__file__).with_name("prepared-caller-fixture")
PREPARE_SHA256 = "d070e7fe78cf35f69dff83a9ac0ba3447d6e6e927290e8c3d7b411bc2bdb5ba2"


def verify(root, offer, service, completion, *, native_outer=False):
    for arm in ("admitted", "refused"):
        host = json.loads((root/arm/"host.json").read_bytes())
        if (host.get("caller_launch_profile") != PROFILE or host.get("caller_prepare_image") != IMAGE
                or host.get("caller_prepare_wrapper_sha256") != PREPARE_SHA256):
            raise ValueError("unexpected prepared launcher enrollment")
    report = fixed_pair(root,offer,service,completion,native_outer=native_outer)
    for arm in report["arms"].values():
        if arm["host_lifetime_summary"]["exchange_host_by_role"]["caller_cli"] != [0,0]:
            raise ValueError("caller preparation overlaps exchange")
    if root.resolve() == ARCHIVE.resolve():
        if json.loads(json.dumps(report)) != json.loads((ARCHIVE/"verified.json").read_bytes()):
            raise ValueError("prepared archive differs from replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
