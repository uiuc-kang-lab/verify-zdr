"""Verify two fixed-relay actions and replay the launcher's public byte and PMU ledgers."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from private_completion_hardware import both
from private_completion_counts import compare,exchange,profile
from private_completion_host_shape import shape
from private_fixed_relay import PROFILE,NATIVE_PROFILE

ARCHIVE=Path(__file__).with_name("fixed-relay-fixture")


def verify(root,offer,service,completion,*,native_outer=False):
    outer_profile=NATIVE_PROFILE if native_outer else PROFILE
    actions=both(root,offer,service,completion)
    lifetimes=[]
    domains=[]
    profiles=[]
    arms={}
    for arm,action in zip(("admitted","refused"),actions):
        path=root/arm
        host=json.loads((path/"host.json").read_bytes())
        if host.get("ingress_relay")!=outer_profile:
            raise ValueError("different reported host relay profile")
        encoded=(path/"host-lifecycle.json").read_bytes()
        record=json.loads(encoded)
        profiles.append(profile(host))
        domains.append((record["boot_id"],record["pid_namespace"]))
        lifetime=exchange(record,host,action["completion"]["challenge"])
        if native_outer:
            from native_serial_bytes import check_enrollment
            check_enrollment(host.get("native_transfer_mapping"),host.get("host_lifecycle_root_tid"))
        lifetimes.append(lifetime)
        arms[arm]=dict(ingress=shape(path,action["ingress_wire_sha256"],outer_profile,
                                    byte_cuts=host.get("receipt_sweeps")=="outer-request-response-bytes-v2"),
                       signed_action=action,host_lifetime_summary=lifetime[0],trace_sha256=sha256(encoded).hexdigest())
    if domains[0]!=domains[1]:
        raise ValueError("different host counter domain")
    if profiles[0]!=profiles[1]:
        raise ValueError("different launcher profiles across fixed-relay actions")
    report=dict(arms=arms,host=compare(*lifetimes))
    if root.resolve()==ARCHIVE.resolve():
        archived=json.loads((root/"verified.json").read_bytes())
        # Some library cut labels are tuples before JSON serialization.
        if json.loads(json.dumps(report))!=archived:
            raise ValueError("fixed-relay archive differs from the verified host or guest reports")
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-outer",action="store_true")
    for name in ("root","offer","service","completion"):
        cli.add_argument(name,type=Path)
    print(json.dumps(verify(**vars(cli.parse_args())),indent=2))
