"""Check standby placement on restricted, shared and separated CPU domains."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from standby_worker import check_memory_placement,memory_placement,observe_topology,partition,verify_relay_domains


def check():
    available=set(range(8))
    def topology(cpu):
        return dict(siblings=[cpu & ~1,cpu | 1],
                    last_cache_cpus=sorted(range(cpu//4*4,cpu//4*4+4)),
                    numa_cpus=sorted(available))

    assert partition(available,topology)==(0,[0,1],[4,5,6,7])
    try:
        partition(available,topology,True)
    except ValueError:
        pass
    else:
        raise AssertionError("one NUMA node qualified as disjoint")

    def split(cpu):
        info=topology(cpu)
        info["numa_cpus"]=info["last_cache_cpus"]
        return info

    # The first allowed CPU lacks its sibling and cannot host the worker.
    assert partition(available-{1},split,True)==(2,[2,3],[4,5,6,7])
    evidence=dict(last_cache_cpus=[0,1,2,3],numa_cpus=[0,1,2,3],
                  relay_domains=[dict(cpus=[4,5],last_cache_cpus=[4,5,6,7],numa_cpus=[4,5,6,7])])
    verify_relay_domains(evidence,{4,5},True)
    shared=deepcopy(evidence)
    shared["numa_cpus"]=sorted(available)
    shared["relay_domains"][0]["numa_cpus"]=sorted(available)
    verify_relay_domains(shared,{4,5})
    try:
        verify_relay_domains(shared,{4,5},True)
    except ValueError:
        pass
    else:
        raise AssertionError("strict runtime check accepted shared NUMA node")
    for field in ("cpus","last_cache_cpus","numa_cpus"):
        changed=deepcopy(evidence)
        changed["relay_domains"][0][field].append(0)
        try:
            verify_relay_domains(changed,{4,5})
        except ValueError:
            pass
        else:
            raise AssertionError("conflicting domain evidence accepted")

    worker,_,relay=partition()
    with TemporaryDirectory() as temp:
        root=Path(temp)
        (root/"cpuset.mems.effective").write_text("1\n")
        (root/"memory.numa_stat").write_text("anon N0=0 N1=2048\nfile N0=8192 N1=0\n")
        sample=memory_placement(root)
        check_memory_placement(sample,1,2048)
        for changed in (dict(sample,allowed_nodes=[0,1]),dict(sample,anonymous_bytes={"N0":1,"N1":2048}),
                        dict(sample,anonymous_bytes={"N1":2047})):
            try:
                check_memory_placement(changed,1,2048)
            except ValueError:
                pass
            else:
                raise AssertionError("invalid worker memory placement accepted")
        live=observe_topology(worker,relay)
        verify_relay_domains(live,set(relay))
        print(f"worker CPU {worker}; relay CPUs {len(relay)}; "
              f"shared LLC {len(set(relay)&set(live['last_cache_cpus']))}; "
              f"shared NUMA node {len(set(relay)&set(live['numa_cpus']))}")


if __name__=="__main__":
    check()
