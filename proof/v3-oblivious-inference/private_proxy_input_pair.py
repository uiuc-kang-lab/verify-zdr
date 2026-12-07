"""Bind the private submission opening to its traced, still-stopped service proxy."""
import argparse
import json
from pathlib import Path

from host_birth_sweeps import cut,interval
from private_completion_counts import marker_fields
from host_task_lifecycle import SWEPT,replay,require
from private_prepared_completion_pair import verify as prepared_pair

ARCHIVE=Path(__file__).with_name("proxy-input-fixture")


def opening(record,host):
    require(record["format"]==SWEPT and host.get("input_boundary")=="service-proxy-birth-v1",
            "missing private input opening")
    tasks=replay(record)
    candidates=[k for k,t in tasks.items() if t["parent"]==1 and t["kind"]=="clone"]
    require(host.get("receipt_sweeps") in ("outer-request-response-v1","outer-request-response-bytes-v2"),
            "missing outer receipt markers")
    fields=marker_fields(host)
    require(len(candidates)==1+len(fields),"missing outer receipt markers")
    birth,request,response=candidates[0],candidates[1],candidates[-1]
    for k,field in zip(candidates[1:],fields):
        require(type(host.get(field)) is int and tasks[k]["tid"]==host[field],"receipt marker TID differs")
    tid=host.get("input_proxy_tid")
    require(type(tid) is int and tid==tasks[birth]["tid"],"input proxy TID differs from recorded birth")
    sample=record["birth_samples"][birth-1]
    cumulative=cut(record,tasks,birth)
    require(cumulative[birth]==(0,0),"proxy already retired at input opening")
    for attr in ("online","cpu_pool","small_hugepages"):
        require(host[f"initial_{attr}"]==host[f"final_{attr}"],"host resources were not restored")
    require(host["remaining_enclaves"]==[] and host["caller_exit"]==0,"private action or cleanup incomplete")
    left=interval(cumulative,cut(record,tasks,request))["bounds"]
    right=interval(cumulative,cut(record,tasks,response))["bounds"]
    result = dict(proxy_tid=tid,birth=birth,sweep_event=sample["event"],
                before_request_birth=request,after_response_birth=response,
                relative_host_at_receipt=[left[0],right[1]],
                launcher_tree_user_before_opening=interval({k:(0,0) for k in tasks},cumulative)["bounds"])
    if len(fields)==4:
        last,first=candidates[2:4]
        result.update(before_last_request_birth=last,first_response_byte_birth=first,
            byte_host_at_receipt=[interval(cumulative,cut(record,tasks,last))["bounds"][0],
                                  interval(cumulative,cut(record,tasks,first))["bounds"][1]])
    return result


def remaining_host_at_receipt(host,helper):
    low,high=host
    start,end=helper
    require(0<=low<=high and 0<=start<=end and start<=high,
            "native receipt work inconsistent with launcher counters")
    return [max(0,low-end),high-start]


def verify(root,offer,service,completion, *, native_outer=False):
    scopes={}
    for role in ("admitted","refused"):
        path=root/role
        scopes[role]=opening(json.loads((path/"host-lifecycle.json").read_bytes()),
                            json.loads((path/"host.json").read_bytes()))
    report=prepared_pair(root,offer,service,completion,native_outer=native_outer)
    for role in scopes:
        summary=report["arms"][role]["host_lifetime_summary"]
        require(summary["host_at_signed_receipt_from_proxy"]["bounds"]==scopes[role]["relative_host_at_receipt"],
                "different measured host receipt bracket")
        if "byte_host_at_receipt" in scopes[role]:
            require(summary["host_at_signed_receipt_from_proxy"]["byte_bounds"]==scopes[role]["byte_host_at_receipt"],
                    "different measured byte receipt bracket")
            if native_outer:
                helper=report["arms"][role]["ingress"]["helper_at_signed_receipt_given_order"]
                scopes[role]["launcher_excluding_native_outer_at_receipt"]=remaining_host_at_receipt(
                    scopes[role]["byte_host_at_receipt"],helper)
    report["input_openings"]=scopes
    if root.resolve()==ARCHIVE.resolve() and json.loads(json.dumps(report))!=json.loads((root/"verified.json").read_bytes()):
        raise ValueError("proxy input archive differs from verified pair")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
