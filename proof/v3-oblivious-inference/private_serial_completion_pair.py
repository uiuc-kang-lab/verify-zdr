"""Attribute the serial service proxy's host retirement on each side of the signed receipt."""
import argparse
import json
from pathlib import Path

from check_receipt_byte_order import FILES
from private_completion_hardware import pins
from host_birth_sweeps import cut, interval
from host_task_lifecycle import replay, require
from private_proxy_input_pair import verify as input_pair
from serial_service_proxy import BODY_WIDTHS, PROFILE, NATIVE_PROFILE

ARCHIVE = Path(__file__).with_name("serial-service-fixture")


def proxy_phases(host, record, opening, *, profile=PROFILE):
    require(profile in (PROFILE, NATIVE_PROFILE) and host.get("service_relay_profile") == profile, "wrong inner service relay")
    tasks = replay(record)
    proxy = opening["birth"]
    require(tasks[proxy]["tid"] == host["input_proxy_tid"]
            and all(t["parent"] != proxy for t in tasks.values()),
            "serial service proxy has a child or wrong identity")
    closing = [k for k,t in tasks.items() if t["parent"] == 1
               and t["tid"] == host["recipient_teardown_cli_pid"]]
    require(len(closing) == 1, "missing unique recipient teardown")
    before, after = opening["before_request_birth"], opening["after_response_birth"]
    require(proxy < before < after < closing[0], "out-of-order service exchange")
    cuts = [cut(record,tasks,b) for b in (proxy,before,after,closing[0])]
    phases = {}
    for name, first, last in zip(("before_request","request_to_response","after_response"),cuts,cuts[1:]):
        span = interval(first,last)
        phases[name] = dict(service_proxy=span["per_task"][proxy],whole_launcher=span["bounds"])
    low = interval(cuts[0],cuts[1])["per_task"][proxy][0]
    high = interval(cuts[0],cuts[2])["per_task"][proxy][1]
    result=dict(proxy_birth=proxy,child_lifetimes=0,phases=phases,proxy_at_signed_receipt=[low,high],
                service_wire_bytes_after_offer=sum(4+n for n in BODY_WIDTHS))
    last=opening["before_last_request_birth"]
    first=opening["first_response_byte_birth"]
    require(before<last<first<after,"out-of-order byte receipt markers")
    left=interval(cuts[0],cut(record,tasks,last))["per_task"][proxy][0]
    right=interval(cuts[0],cut(record,tasks,first))["per_task"][proxy][1]
    result["proxy_at_signed_receipt_from_bytes"]=[left,right]
    return result


def verify(root, offer, service, completion, *, profile=PROFILE, native_outer=False):
    report = input_pair(root,offer,service,completion,native_outer=native_outer)
    report["serial_service"] = {}
    for arm, opening in report["input_openings"].items():
        path = root/arm
        report["serial_service"][arm] = proxy_phases(json.loads((path/"host.json").read_bytes()),
                                                     json.loads((path/"host-lifecycle.json").read_bytes()),
                                                     opening,profile=profile)
    if root.resolve() == ARCHIVE.resolve():
        order=json.loads((root/"source-order.json").read_bytes())
        require(order==dict(origin_sha256=pins()["origin"],staged_sources=FILES),
                "different enrolled program or source-order evidence")
        require(json.loads(json.dumps(report)) == json.loads((ARCHIVE/"verified.json").read_bytes()),
                "serial service archive differs from replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
