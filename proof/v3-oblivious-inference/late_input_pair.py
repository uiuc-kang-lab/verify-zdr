"""Replay the late record opening against the signed caller action and both host counters."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from detached_caller_pmu import evidence
from host_birth_sweeps import cut, interval
from host_task_lifecycle import replay, require
from late_input_control import FLIGHTS, MARKER, PROFILE
from private_prepared_completion_pair import verify as prepared

ARCHIVE = Path(__file__).with_name("late-input-opening-fixture")


def opening(path, row, *, exit_roles=False):
    host = json.loads((path/"host.json").read_bytes())
    require(host["input_boundary"] == PROFILE and host["receipt_sweeps"] == "outer-request-response-bytes-v2",
            "wrong late input opening")
    trace = json.loads((path/"host-lifecycle.json").read_bytes())
    action = row["signed_action"]
    caller = evidence(host, trace, action)
    digest = sha256()
    for flight in FLIGHTS:
        data = (path/f"{flight}.bin").read_bytes()
        digest.update(len(data).to_bytes(4, "big") + data)
    require(digest.hexdigest() == host["public_opening_flights_sha256"],
            "opening differs from the verified public flights")
    tasks = replay(trace)
    def landmark(name):
        matches = [birth for birth,t in tasks.items() if t["kind"] == "clone" and t["parent"] == 1
                   and t["tid"] == host[name]]
        require(len(matches) == 1, "ambiguous opening or receipt marker")
        return matches[0]
    start, last, first = map(landmark, (MARKER, "before_last_request_byte_tid", "response_first_byte_tid"))
    require(start < last < first, "out of order input and receipt markers")
    boundary = cut(trace, tasks, start)
    lower = interval(boundary, cut(trace, tasks, last))["bounds"][0]
    upper = interval(boundary, cut(trace, tasks, first))["bounds"][1]
    prefix = interval({k:(0,0) for k in tasks}, boundary)["bounds"]
    def add(x,y):
        return [a+b for a,b in zip(x,y)]
    result = dict(marker_birth=start, public_flights_sha256=digest.hexdigest(),
                launcher_before_opening=prefix, detached_before_opening=caller["at_input_opening"],
                covered_before_opening=add(prefix,caller["at_input_opening"]),
                launcher_opening_to_receipt=[lower,upper],
                detached_opening_to_receipt=caller["opening_to_signed_receipt_bytes"],
                covered_opening_to_receipt=add([lower,upper],caller["opening_to_signed_receipt_bytes"]))
    marks=("before_request_tid","before_last_request_byte_tid","response_first_byte_tid","response_received_tid")
    counter=host["detached_caller_counter"]
    detached_lo,detached_hi=caller["at_input_opening"]
    landmarks={}
    for i,name in enumerate(marks):
        launcher=interval(boundary,cut(trace,tasks,landmark(name)))["bounds"]
        # The sample immediately preceding this birth and the next sample
        # bound detached work at the tracer's actual between-sweeps cut.
        before=counter["samples"][name][0]
        after=(counter["samples"][marks[i+1]] if i+1<len(marks) else counter["terminal"])[0]
        detached=[before-detached_hi,after-detached_lo]
        landmarks[name]=dict(launcher=launcher,detached=detached,covered=add(launcher,detached))
    total=sum(task["instructions"] for task in tasks.values())
    remaining=[total-prefix[1],total-prefix[0]]
    result.update(covered_at_later_markers=landmarks,launcher_opening_to_exit=remaining,
                  detached_opening_to_exit=caller["opening_to_wrapper_exit"],
                  covered_opening_to_exit=add(remaining,caller["opening_to_wrapper_exit"]))
    from check_reserved_caller import CALLER as RESERVED
    if "caller_readiness" in host and host["caller_sha256"]!=RESERVED:
        from caller_ready_control import verify
        from private_proxy_input_pair import remaining_host_at_receipt
        proof=json.loads(Path(__file__).with_name("ready-caller-read.json").read_bytes())
        verify(host,path,proof["caller_sha256"])
        stdin=proof["opening_to_request_instructions"]
        require(stdin==[proof["after_first_syscall"],proof["complete_instructions"]+
                        len(proof["after_send_syscall_before_stdin"])],"wrong readiness cut arithmetic")
        result["ready_caller_given_provider_profile"]=dict(
            opening_to_request_entry=stdin,
            detached_outside_stdin_to_first_request_marker=remaining_host_at_receipt(
                landmarks["before_request_tid"]["detached"],stdin),
            detached_outside_stdin_to_receipt=remaining_host_at_receipt(
                caller["opening_to_signed_receipt_bytes"],stdin))
    if exit_roles:
        from late_exit_roles import partition
        result["exit_roles"]=partition(trace,tasks,host,start,caller["opening_to_wrapper_exit"])
    ingress = row["ingress"]
    if "helper_at_signed_receipt_given_order" in ingress:
        flights = ingress["flights"][:4]
        require(tuple(f["flight"] for f in flights) == FLIGHTS, "different native opening schedule")
        # Each fully forwarded flight performed three ordinary helper invocations.
        completed = sum(3*30 + 40*f["wire_bytes"] for f in flights)
        residual = [n-completed for n in ingress["helper_at_signed_receipt_given_order"]]
        remaining_helper=ingress["helper_instructions"]-completed
        require(residual==[6426,6477] and remaining_helper==666050 and residual[1]<=upper
                and remaining_helper<=remaining[0], "inconsistent late native helper interval")
        result.update(native_outer_before_opening=completed,
                      native_outer_opening_to_receipt_given_order=residual,
                      native_outer_opening_to_complete_given_order=remaining_helper,
                      launcher_outside_native_outer_opening_to_receipt=[
                          max(0,lower-residual[1]),upper-residual[0]])
    return result


def campaign_audit(root):
    from host_group_lifecycle import FORMAT, attempts
    campaign = json.loads((root/"attempts.json").read_bytes())
    records = []
    accepted = []
    seen_ids=set()
    for index,entry in enumerate(campaign,1):
        arm, location = entry["arm"], entry["path"]
        require(entry["id"]==f"{index:02d}-{arm}" and entry["id"] not in seen_ids,
                "duplicate or missing campaign ordinal")
        seen_ids.add(entry["id"])
        require(arm in ("admitted","refused") and
                (location==arm or Path(location).parts==("diagnostics", entry["id"])),
                "unexpected campaign attempt path")
        folder = root/location
        trace = json.loads((folder/"host-lifecycle.json").read_bytes())
        groups = json.loads((folder/"task-groups.json").read_bytes())
        host = json.loads((folder/"host.json").read_bytes())
        require(host["public_synthetic_fixture"] == arm and
                trace["challenge_sha256"] == sha256(bytes.fromhex(host["public_challenge"])).hexdigest(),
                "campaign attempt differs from launcher")
        records.append(dict(format=FORMAT,trace=trace,groups=groups))
        if location==arm:
            accepted.append(arm)
    require(sorted(accepted)==["admitted","refused"], "missing accepted actions")
    audit = attempts(records)
    for entry, result in zip(campaign,audit["results"]):
        passed = result.get("strict_status_qualified",False) and result["root_wait_status"]==0
        require(passed == (entry["path"]==entry["arm"]), "unexpected campaign qualification")
    return audit


def caller_order(root,caller_stage=None,caller_elf=None, *, ready=False, reserved=False):
    if reserved:
        from check_reserved_caller import CALLER,check
        order=json.loads(Path(__file__).with_name("reserved-caller.json").read_bytes())
        require(ready and order["caller_sha256"]==CALLER,"different reserved caller enrollment")
        if caller_elf is not None:
            require(check(caller_elf)==order,"different reserved caller ELF order")
        require(caller_stage is None,"use the release ELF for the reserved order check")
        return order
    if ready:
        from caller_ready_control import enrollment
        from check_ready_caller_order import check as ready_check
        order=json.loads(Path(__file__).with_name("caller-ready-order.json").read_bytes())
        require(order["caller_sha256"] == enrollment()["caller_sha256"],"different ready caller order")
        if caller_stage is not None or caller_elf is not None:
            require(caller_stage is not None and caller_elf is not None and
                    ready_check(caller_stage,caller_elf) == order,"different compiled readiness order")
        return order
    from check_late_caller_order import SOURCES, check
    from private_completion_hardware import pins
    raw=(root/"late-caller-order.json").read_bytes()
    require(sha256(raw).hexdigest()=="c123d233be5a4107ec50747bc3a0a3c20c09d32bdf426d317a623710564f599a",
            "different enrolled caller-order report")
    order=json.loads(raw)
    require(order["sources"]==SOURCES and order["caller_sha256"]==pins()["caller"]
            and order["private_width"]==65, "different origin of caller-order certificate")
    if caller_stage is not None or caller_elf is not None:
        require(caller_stage is not None and caller_elf is not None and
                check(caller_stage,caller_elf)==order, "caller order differs from compiled enrollment")
    return order


def verify(root, offer, service, completion, *, native_outer=False, caller_stage=None, caller_elf=None, caller_ready=False, reserved_caller=False):
    from check_reserved_caller import CALLER as RESERVED
    caller_ready=caller_ready or reserved_caller
    report = prepared(root, offer, service, completion, native_outer=native_outer)
    for arm in report["arms"]:
        host=json.loads((root/arm/"host.json").read_bytes())
        require((host["caller_sha256"]==RESERVED)==reserved_caller,"unexpected reserved caller identity")
        require(("caller_readiness" in host)==caller_ready,"unexpected caller readiness profile")
    scopes = {arm:opening(root/arm, row,exit_roles=True) for arm,row in report["arms"].items()}
    admitted, refused = [scopes[arm]["covered_opening_to_receipt"] for arm in ("admitted","refused")]
    report["late_openings"] = scopes
    report["covered_opening_to_receipt_refused_minus_admitted"] = [refused[0]-admitted[1],
                                                                  refused[1]-admitted[0]]
    admitted_end,refused_end=[scopes[arm]["covered_opening_to_exit"] for arm in ("admitted","refused")]
    report["covered_opening_to_exit_refused_minus_admitted"]=[refused_end[0]-admitted_end[1],
                                                             refused_end[1]-admitted_end[0]]
    roles={}
    for phase,values in scopes["admitted"]["exit_roles"].items():
        other=scopes["refused"]["exit_roles"][phase]
        roles[phase]={k:[other[k][0]-bounds[1],other[k][1]-bounds[0]] for k,bounds in values.items()}
    report["exit_roles_refused_minus_admitted"]=roles
    if caller_ready or caller_stage is not None or caller_elf is not None or root.resolve()==ARCHIVE.resolve():
        report["enrolled_caller_order"]=caller_order(root,caller_stage,caller_elf,ready=caller_ready,reserved=reserved_caller)
    if (root/"attempts.json").is_file():
        report["attempts"]=campaign_audit(root)
    if root.resolve() == ARCHIVE.resolve():
        require("attempts" in report and json.loads(json.dumps(report))==json.loads((root/"verified.json").read_bytes()),
                "archive differs from complete live replay")
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--reserved-caller",action="store_true",help="require the public-reservation caller identity")
    cli.add_argument("--caller-ready",action="store_true",help="require acknowledgement from the separately enrolled caller")
    cli.add_argument("--native-outer", action="store_true")
    cli.add_argument("--caller-stage", type=Path)
    cli.add_argument("--caller-elf", type=Path)
    for name in ("root", "offer", "service", "completion"):
        cli.add_argument(name, type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())), indent=2))
