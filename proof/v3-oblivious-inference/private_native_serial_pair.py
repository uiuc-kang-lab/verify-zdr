"""Account for the enrolled native byte loop inside the signed childless service proxy windows."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_receipt_byte_order import FILES
from host_task_lifecycle import require
from native_serial_bytes import IMAGE, PIN, PROFILE
from private_completion_hardware import pins
from private_serial_completion_pair import verify as serial_pair

ARCHIVE = Path(__file__).with_name("native-serial-service-fixture")


def native_work(offer_size,proxy):
    require(177<=offer_size<=12438,"invalid inner service offer")
    # Seven frames invoke transfer once each for header, body and write.
    # Successful loop cost is 30 + 20*n per invocation.
    transferred=2630+2*offer_size
    work=21*30+20*transferred
    require(work<=proxy[0]<=proxy[1],"helper work exceeds the measured service proxy")
    return dict(service_offer_bytes=offer_size,successful_helper_invocations=21,
                helper_bytes=transferred,helper_instructions=work,
                other_proxy_instructions=[proxy[0]-work,proxy[1]-work])


def verify(root,offer,service,completion, *, native_outer=False):
    require(sha256(IMAGE.read_bytes()).hexdigest()==PIN,"different native service relay ELF")
    report=serial_pair(root,offer,service,completion,profile=PROFILE,native_outer=native_outer)
    report["native_relay_sha256"]=PIN
    report["native_work"]={}
    for arm,row in report["arms"].items():
        size=(root/arm/"service-offer.bin").stat().st_size
        bounds=row["host_lifetime_summary"]["exchange_host_by_role"]["service_proxy"]
        report["native_work"][arm]=native_work(size,bounds)
    if root.resolve()==ARCHIVE.resolve():
        require(json.loads((root/"source-order.json").read_bytes())==dict(origin_sha256=pins()["origin"],staged_sources=FILES),
                "different native archive source-order evidence")
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "native archive differs from replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
