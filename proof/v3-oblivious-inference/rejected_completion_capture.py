"""Retain an authentic completion whose launcher trace failed strict exit replay."""
from hashlib import sha256
import json
import os

from host_task_lifecycle import replay, require
from private_completion_hardware import signed_action


def check(path,arm,offer,service,completion):
    raw=(path/"host-lifecycle.raw.json").read_bytes()
    record=json.loads(raw)
    host_bytes=(path/"host.json").read_bytes()
    host=json.loads(host_bytes)
    action=signed_action(path,arm,offer,service,completion)
    require(sha256(bytes.fromhex(action["completion"]["challenge"])).hexdigest()==record["challenge_sha256"],
            "rejected trace is from another action")
    try:
        replay(record)
    except ValueError as exc:
        require(str(exc)=="unmatched terminal exit","different diagnostic failure")
    else:
        raise ValueError("diagnostic trace unexpectedly passed strict replay")
    births={}
    notices={}
    finals={}
    for event,tid,birth,*data in record["events"]:
        if event in ("root","fork","vfork","clone"):
            births[birth]=(event,tid,data[0])
        elif event=="ending":
            notices[birth]=data[0]
        elif event=="exit":
            finals[birth]=data[0]
    mismatches=[birth for birth in births if notices.get(birth)!=finals.get(birth)]
    require(len(mismatches)==1,"different count of rejected terminal statuses")
    child=mismatches[0]
    kind,tid,manager=births[child]
    require(kind=="clone" and births[manager][1]==host["recipient"]["ProcessID"] and
            finals[manager]==notices[manager]==finals[child], "different rejected manager trace")
    require(host["remaining_enclaves"]==[] and host["caller_exit"]==0 and
            all(host["initial_"+key]==host["final_"+key] for key in ("cpu_pool","online","small_hugepages")),
            "rejected attempt failed caller verification or resource restoration")
    return dict(trace_sha256=sha256(raw).hexdigest(),host_sha256=sha256(host_bytes).hexdigest(),
                strict_replay_error="unmatched terminal exit",child_birth=child,child_tid=tid,
                child_exit_notice=notices[child],child_final_wait_status=finals[child],
                child_final_exit_code=os.waitstatus_to_exitcode(finals[child]),
                recipient_manager_birth=manager,recipient_manager_tid=births[manager][1],
                manager_exit_notice=notices[manager],manager_final_wait_status=finals[manager],
                initial_and_restored={key:host["initial_"+key] for key in ("cpu_pool","online","small_hugepages")},
                remaining_enclaves=host["remaining_enclaves"],signed_action=action)
