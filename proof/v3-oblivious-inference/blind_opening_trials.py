"""Independently replay numbered late-draw trials, including repeated public fixtures."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from host_group_lifecycle import FORMAT, attempts
from host_task_lifecycle import require
from late_input_control import PROFILE as LATE_INPUT
from late_input_pair import caller_order, opening
from native_serial_bytes import PROFILE as NATIVE_SERVICE, check_enrollment
from private_completion_counts import exchange
from private_completion_hardware import signed_action
from private_completion_host_shape import shape
from private_fixed_relay import NATIVE_PROFILE
from private_ingress_hardware import IMAGE
from private_native_serial_pair import native_work
from private_prepared_completion_pair import PREPARE_SHA256
from public_marker import check_enrollment as check_markers
from random_opening_fixture import SELECTION


RESERVED_ARCHIVE = Path(__file__).with_name("reserved-caller-random-fixture")
RESERVED_PLAN_SHA256 = "d8d81953d89beb4c2b7ddf8ce267d14c2bd87c0199a747505a6d3f2369719eca"
JOINED_ARCHIVE = Path(__file__).with_name("joined-service-random-fixture")
JOINED_PLAN_SHA256 = "8a0f2045e2b9c903d22a778cdd84b581649e3a47ed8f1fd4aae85a6980115ee6"
READY_ARCHIVE = Path(__file__).with_name("caller-ready-random-fixture")


def reporting(host, required):
    if not required and "public_fixture_reporting" not in host:
        return
    from prepared_fixture_records import ARMS, PIN, PROFILE, REPORT_PROFILE
    require(host.get("public_fixture_reporting")==REPORT_PROFILE
            and host.get("public_fixture_selector_sha256")==PIN
            and host.get("public_fixture_record_preparation")==PROFILE
            and host.get("public_fixture_draw_preparation")=="loaded-before-provision-v1",
            "different deferred reporting enrollment")
    arm=host.get("public_synthetic_fixture")
    if "public_synthetic_fixture" in host or "public_fixture_selection" in host:
        require(arm in ARMS and host.get("public_fixture_selection")==SELECTION,
                "inconsistent deferred fixture draw")
    if "public_input_sha256" in host:
        require(arm in ARMS,"digest without a fixture draw")
        record=Path(__file__).with_name("native-gate-fixture")/arm/"private.record"
        require(host["public_input_sha256"]==sha256(record.read_bytes()).hexdigest(),
                "different deferred fixture digest")


def enroll(host, *, preloaded_selector=False, named_fixture=None, prepared_records=False):
    if prepared_records or "public_fixture_record_preparation" in host or "public_fixture_selector_sha256" in host:
        from prepared_fixture_records import PIN, PROFILE
        require(named_fixture is None and host.get("public_fixture_record_preparation")==PROFILE
                and host.get("public_fixture_selector_sha256")==PIN
                and host.get("public_fixture_draw_preparation")=="loaded-before-provision-v1",
                "different prepared record selector enrollment")
    if named_fixture is None:
        require(host.get("public_fixture_selection")==SELECTION,"different late draw selection profile")
    else:
        require(host.get("public_synthetic_fixture")==named_fixture and "public_fixture_selection" not in host
                and "public_fixture_draw_preparation" not in host and not preloaded_selector,
                "different named fixture or unexpected random draw")
    if preloaded_selector:
        require(host.get("public_fixture_draw_preparation")=="loaded-before-provision-v1",
                "fixture selector was not enrolled before provisioning")
    require(host.get("input_boundary")==LATE_INPUT
            and host.get("service_connect_profile")=="before-proxy-birth-v1"
            and host.get("service_relay_profile")==NATIVE_SERVICE and host.get("ingress_relay")==NATIVE_PROFILE
            and host.get("receipt_sweeps")=="outer-request-response-bytes-v2",
            "different late draw, preconnection or relay profile")
    require(host.get("caller_launch_profile")=="prepared-detached-v1"
            and host.get("caller_prepare_image")==IMAGE and
            host.get("caller_prepare_wrapper_sha256")==PREPARE_SHA256,"different pinned prepared wrapper")
    require(host.get("service_connection_before_proxy")==dict(cid=host["service"]["EnclaveCID"],
            port=5000,pid=host["host_lifecycle_root_tid"]),"different connected service peer or owner")
    check_enrollment(host.get("native_transfer_mapping"), host.get("host_lifecycle_root_tid"))


def distinct_actions(rows):
    modules=set()
    epochs=set()
    challenges=set()
    for row in rows:
        signed=row.get("signed_action")
        if signed is None:
            continue
        pair=(signed["origin_module"],signed["service_module"])
        epoch=signed["completion"]["epoch"]
        challenge=signed["completion"]["challenge"]
        require(len(set(pair))==2 and not modules.intersection(pair) and epoch not in epochs and
                challenge not in challenges,"reused signed guest lifetime or caller action")
        modules.update(pair)
        epochs.add(epoch)
        challenges.add(challenge)


def reserved_campaign(root, rows, records, plan_sha256=RESERVED_PLAN_SHA256):
    require(sha256((root/"campaign.json").read_bytes()).hexdigest()==plan_sha256 and
            len(records)==2 and [r["id"] for r in rows]==["01","02"],"different preregistered reserved caller trials")
    digests=json.loads((root/"capture-integrity.json").read_bytes())
    require(set(digests)=={"01","02"},"wrong capture digest inventory")
    for row,record in zip(rows,records):
        key=row["id"]
        require(sha256((json.dumps(record,indent=2)+"\n").encode()).hexdigest()==digests[key],
                "different archived group tracer capture")
        host=json.loads((root/key/"host.json").read_bytes())
        from check_reserved_caller import CALLER
        require(host["caller_sha256"]==CALLER and host["remaining_enclaves"]==[] and
                all(host["initial_"+field]==host["final_"+field]==expected for field,expected in
                    (("online","0,2-32,34-63"),("cpu_pool","1,33"),("small_hugepages",0))),
                "different reserved caller or unrecovered campaign resources")


def verify(root, offer, service, completion, *, caller_stage=None, caller_elf=None, caller_ready=False, reserved_caller=False, preloaded_selector=False, named_fixture=None, prepared_records=False, joined_service=False, deferred_reporting=False, native_markers=False):
    from check_reserved_caller import CALLER as RESERVED
    caller_ready=caller_ready or reserved_caller
    ledger=json.loads((root/"attempts.json").read_bytes())
    require(type(ledger) is list and len(ledger)>0, "no numbered trials")
    rows=[]
    records=[]
    for i,entry in enumerate(ledger,1):
        ident=f"{i:02d}"
        require(entry==dict(id=ident,path=ident),"missing, duplicate or non-neutral trial ordinal")
        folder=root/ident
        host=json.loads((folder/"host.json").read_bytes())
        trace=json.loads((folder/"host-lifecycle.json").read_bytes())
        require(trace["challenge_sha256"]==sha256(bytes.fromhex(host["public_challenge"])).hexdigest(),
                "trace differs from trial challenge")
        groups=json.loads((folder/"task-groups.json").read_bytes())
        records.append(dict(format=FORMAT,trace=trace,groups=groups))
        rows.append(dict(id=ident))
    audit=attempts(records)
    qualified=0
    for row,envelope,evaluation in zip(rows,records,audit["results"]):
        folder=root/row["id"]
        host=json.loads((folder/"host.json").read_bytes())
        check_markers(host,native_markers)
        if "public_marker_profile" in host:
            row["public_marker_profile"]=host["public_marker_profile"]
        reporting(host,deferred_reporting)
        if "public_fixture_reporting" in host:
            row["public_fixture_reporting"]=host["public_fixture_reporting"]
        trace=envelope["trace"]
        if not (folder/"caller-public-evidence.bin").exists():
            require(evaluation.get("root_wait_status",0)!=0 and host.get("caller_exit")!=0,
                    "missing evidence for completed or unconfirmed launcher")
            row.update(qualification="launcher failed before signed evidence",
                       public_fixture=host.get("public_synthetic_fixture"),
                       host_report_sha256=sha256((folder/"host.json").read_bytes()).hexdigest())
            continue
        if "public_fixture_reporting" in host:
            require("public_input_sha256" in host,"signed exchange missing deferred digest")
        enroll(host,preloaded_selector=preloaded_selector,named_fixture=named_fixture,prepared_records=prepared_records)
        if preloaded_selector:
            row["public_fixture_draw_preparation"]=host["public_fixture_draw_preparation"]
        require(("caller_readiness" in host) == caller_ready, "unexpected blind-trial caller readiness")
        require((host["caller_sha256"]==RESERVED)==reserved_caller,"unexpected reserved caller identity")
        arm=host["public_synthetic_fixture"]
        require(arm in ("admitted","refused"),"invalid post-opening arm")
        signed=signed_action(folder,arm,offer,service,completion,joined_service=joined_service)
        require(signed["completion"]["challenge"]==host["public_challenge"],"wrong signed challenge")
        row.update(public_fixture=arm,signed_action=signed,
                   ingress=shape(folder,signed["ingress_wire_sha256"],NATIVE_PROFILE,byte_cuts=True))
        if not evaluation.get("strict_status_qualified",False) or evaluation["root_wait_status"]!=0:
            row["qualification"]="strict lifecycle or launcher failure"
            continue
        summary,_=exchange(trace,host,row["signed_action"]["completion"]["challenge"])
        row["service_helper"]=native_work((folder/"service-offer.bin").stat().st_size,
                                           summary["exchange_host_by_role"]["service_proxy"])
        row["late_opening"]=opening(folder,row)
        if "public_fixture_record_preparation" in host:
            from private_proxy_input_pair import remaining_host_at_receipt
            late=row["late_opening"]
            outer=late["native_outer_opening_to_receipt_given_order"]
            row["prepared_fixture_selector"]=dict(image_sha256=host["public_fixture_selector_sha256"],
                instructions=876, launcher_outside_selector_and_native_outer_at_receipt=
                remaining_host_at_receipt(late["launcher_opening_to_receipt"],[n+876 for n in outer]))
        row["qualification"]="passed"
        qualified+=1
    distinct_actions(rows)
    require({p.name for p in root.iterdir() if p.is_dir() and p.name.isdecimal()} ==
            {entry["id"] for entry in ledger},"numbered trial omitted from manifest")
    report=dict(attempts=audit,qualified=qualified,failed=len(rows)-qualified,trials=rows,
                enrolled_caller_order=caller_order(root,caller_stage,caller_elf,ready=caller_ready,reserved=reserved_caller))
    if root.resolve()==RESERVED_ARCHIVE.resolve():
        require(reserved_caller and prepared_records and named_fixture is None,"different reserved caller campaign")
        reserved_campaign(root,rows,records)
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "canonical reserved caller archive differs from signed replay")
    if root.resolve()==JOINED_ARCHIVE.resolve():
        require(joined_service and reserved_caller and prepared_records and preloaded_selector and named_fixture is None,
                "different joined service campaign")
        reserved_campaign(root,rows,records,JOINED_PLAN_SHA256)
        from joined_marker_counts import compare
        require(compare(report)==json.loads((root/"marker-counts.json").read_bytes()),
                "canonical joined marker counts differ from signed replay")
        for row in rows:
            restored=json.loads((root/row["id"]/"restored.json").read_bytes())
            require(restored==dict(enclaves=[],online="0,2-32,34-63",cpu_pool="1,33",small_hugepages=0),
                    "resource snapshot differs after joined trial")
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "canonical joined archive differs from signed replay")
    if root.resolve() in (JOINED_ARCHIVE.resolve(), RESERVED_ARCHIVE.resolve()):
        from joined_marker_counts import attribution
        require(attribution(root,report)==json.loads((root/"marker-roles.json").read_bytes()),
                "archived marker task counts differ from signed replay")
    if root.resolve()==READY_ARCHIVE.resolve():
        require(caller_ready and preloaded_selector and named_fixture is None and [r["id"] for r in rows]==["01","02"],
                "canonical readiness enrollment or registered trials differ")
        require(json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "canonical readiness archive differs from signed replay")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-markers",action="store_true",help="require the preloaded pthread receipt marker")
    cli.add_argument("--deferred-reporting",action="store_true",help="require qualification formatting after exchange exit")
    cli.add_argument("--joined-service",action="store_true",help="require the joined evaluator service and its matching origin")
    cli.add_argument("--prepared-records",action="store_true",help="require both preloaded records and the enrolled selector")
    cli.add_argument("--preloaded-selector",action="store_true",help="require the selector loading report before provisioning on each signed trial")
    cli.add_argument("--reserved-caller",action="store_true",help="require the distinct public-reservation ELF")
    cli.add_argument("--caller-ready",action="store_true",help="require the separately enrolled cooperative caller")
    cli.add_argument("--caller-stage",type=Path)
    cli.add_argument("--caller-elf",type=Path)
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
