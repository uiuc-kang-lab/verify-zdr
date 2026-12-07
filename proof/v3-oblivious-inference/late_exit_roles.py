"""Partition the covered late-opening interval through launcher exit by enrolled lifetime."""
from host_birth_sweeps import cut, interval
from host_task_lifecycle import require


def partition(trace,tasks,host,start,caller):
    from private_completion_counts import role_counts
    def member(pid):
        found=[b for b,t in tasks.items() if t["tid"]==pid]
        require(len(found)==1,"ambiguous role lifetime")
        return found[0]
    teardown=member(host["recipient_teardown_cli_pid"])
    direct=[b for b,t in tasks.items() if t["parent"]==1 and b>=teardown]
    require(len(direct)==6 and all(tasks[b]["kind"] in ("fork","vfork") for b in direct)
            and all(any(e[0]=="exec" and e[2]==b for e in trace["events"]) for b in direct),
            "unknown successful teardown child schedule")
    # On the ordinary enrolled launcher path: three describe calls, two terminate
    # calls and the final prepared-wrapper docker rm CLI. Ptrace stores no argv.
    anchors={1:"launcher",member(host["input_proxy_tid"]):"service_proxy",
             member(host["service"]["ProcessID"]):"service_manager",
             member(host["recipient"]["ProcessID"]):"recipient_manager",
             direct[-1]:"final_cleanup_cli_family"}
    anchors.update({b:"enclave_cleanup_cli_families" for b in direct[:-1]})
    opening=cut(trace,tasks,start)
    closing=cut(trace,tasks,teardown)
    end={b:(t["instructions"],t["instructions"]) for b,t in tasks.items()}
    result={}
    for label,a,b,detached in (("opening_to_teardown",opening,closing,caller),
                              ("teardown_to_exit",closing,end,[0,0]),
                              ("opening_to_exit",opening,end,caller)):
        roles=role_counts(tasks,anchors,a,b)
        roles["detached_caller"]=detached
        total=interval(a,b)["bounds"]
        require([sum(v[i] for v in roles.values()) for i in (0,1)]==
                [total[i]+detached[i] for i in (0,1)],"role subtotal mismatch")
        result[label]=roles
    return result
