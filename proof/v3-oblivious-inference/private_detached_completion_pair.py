"""Join the connected caller's own PMU to the signed receipt and disjoint launcher counters."""
import argparse
import json
from pathlib import Path

from check_receipt_byte_order import FILES
from detached_caller_pmu import evidence
from host_task_lifecycle import require
from native_serial_bytes import PROFILE
from private_completion_hardware import pins
from private_native_serial_pair import verify as native_pair

ARCHIVE=Path(__file__).with_name("detached-caller-pmu-fixture")
NATIVE_ARCHIVE=Path(__file__).with_name("native-outer-caller-fixture")


def native_subsets(outer,inner,roles):
    """Subtract only work known to be inside the corresponding aggregate."""
    outer_work=outer["helper_instructions"]
    inner_work=inner["helper_instructions"]
    require(outer_work<=roles["launcher"][0] and inner_work<=roles["service_proxy"][0],
            "relay helper exceeds its host role")
    total=[sum(bounds[i] for bounds in roles.values()) for i in (0,1)]
    helpers=outer_work+inner_work
    lower,upper=outer["helper_at_signed_receipt_given_order"]
    require(0<=lower<=upper<=outer_work and upper-lower==51,
            "inconsistent outer-helper receipt price")
    return dict(outer_helper=outer_work,inner_helper=inner_work,complete_helpers=helpers,
                whole_launcher_window=total,launcher_outside_both_helpers=[x-helpers for x in total])


def verify(root,offer,service,completion, *, native_outer=False):
    report=native_pair(root,offer,service,completion,native_outer=native_outer)
    report["detached_caller"]={}
    for arm,row in report["arms"].items():
        path=root/arm
        host=json.loads((path/"host.json").read_bytes())
        lifecycle=json.loads((path/"host-lifecycle.json").read_bytes())
        require(host.get("service_relay_profile")==PROFILE,"wrong native service proxy")
        caller=evidence(host,lifecycle,row["signed_action"])
        launcher=row["host_lifetime_summary"]["host_at_signed_receipt_from_proxy"]["byte_bounds"]
        bracket=caller["proxy_to_signed_receipt_byte_bounds"]
        caller["launcher_plus_caller_at_receipt"]=[a+b for a,b in zip(launcher,bracket)]
        report["detached_caller"][arm]=caller
    yes=report["detached_caller"]["admitted"]
    no=report["detached_caller"]["refused"]
    report["detached_comparison"]={"terminal_refused_minus_admitted":no["enrollment_to_exit"]-yes["enrollment_to_exit"]}
    for key in ("proxy_to_signed_receipt_byte_bounds","launcher_plus_caller_at_receipt"):
        lo,hi=yes[key]
        left,right=no[key]
        report["detached_comparison"][key+"_refused_minus_admitted"]=[left-hi,right-lo]
    selected=NATIVE_ARCHIVE if native_outer else ARCHIVE
    if native_outer:
        report["relay_subsets"]={}
        for arm,row in report["arms"].items():
            summary=row["host_lifetime_summary"]
            subsets=native_subsets(row["ingress"],report["native_work"][arm],summary["exchange_host_by_role"])
            # The collector waits for the pidfd and empty cgroup in exchange(),
            # before recipient teardown. No detached instructions run afterwards.
            caller_window=report["detached_caller"][arm]["proxy_to_wrapper_exit"]
            subsets["launcher_plus_caller_at_teardown"]=[h+c for h,c in zip(subsets["whole_launcher_window"],caller_window)]
            report["relay_subsets"][arm]=subsets
        yes=report["relay_subsets"]["admitted"]["launcher_plus_caller_at_teardown"]
        no=report["relay_subsets"]["refused"]["launcher_plus_caller_at_teardown"]
        report["detached_comparison"]["launcher_plus_caller_at_teardown_refused_minus_admitted"]=[no[0]-yes[1],no[1]-yes[0]]
    if native_outer and (root/"diagnostics").exists():
        from rejected_completion_capture import check
        report["excluded_attempts"]={}
        for path in sorted((root/"diagnostics").iterdir()):
            host=json.loads((path/"host.json").read_bytes())
            arm=host["public_synthetic_fixture"]
            require(arm in ("admitted","refused"),"unknown diagnostic fixture")
            report["excluded_attempts"][path.name]=check(path,arm,offer,service,completion)
    if root.resolve()==selected.resolve():
        if native_outer:
            require("admitted-attempt-01" in report.get("excluded_attempts",{}),"missing rejected native qualification attempt")
        require(json.loads((root/"source-order.json").read_bytes())==dict(origin_sha256=pins()["origin"],staged_sources=FILES),
                "detached archive source or origin differs")
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "detached caller archive differs from replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
