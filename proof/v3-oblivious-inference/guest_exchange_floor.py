"""Bind the enrolled callback and parent wipe to one signed pair of birth-sweep cuts."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

import host_birth_sweeps
import host_exchange_envelope
from check_recipient_completion_order import SERVICE_BOUND, check as signing_order


def native(image, identity):
    guest=json.loads(identity.read_bytes())
    actual=hashlib.sha256(image.read_bytes()).hexdigest()
    if (actual!=SERVICE_BOUND or guest["entry"]!="/usr/bin/v3-recipient-origin" or
            guest["components"][guest["entry"]]["sha256"]!=actual):
        raise ValueError("different enrolled recipient origin")
    wipe=signing_order(image)
    rounds,remainder=divmod(wipe["bytes"],wipe["stride"])
    if remainder or (wipe["initial"],wipe["iteration"],rounds)!=(1,8,896):
        raise ValueError("different successful wipe")
    scrub=wipe["initial"]+rounds*wipe["iteration"]
    # The native checker imports from the earlier padded-x86 proof directory.
    # Its replay_session module has a different signed-transcript interface.
    original_path=list(sys.path)
    try:
        from check_recipient_slot_count import check as slot_count
        slots=slot_count(image)["fixtures"]
    finally:
        sys.path[:]=original_path
    floors={name:row["accepted_including_validator"]+scrub for name,row in slots.items()}
    actual=dict(WIPE_INIT=wipe["initial"],WIPE_ITER=wipe["iteration"],WIPE_STRIDE=wipe["stride"],
                WIPE_BYTES=wipe["bytes"],ADMITTED=floors["admitted"],REFUSED=floors["refused"])
    model=Path(__file__).with_name("guest_exchange_floor.rs").read_text()
    if {k:int(v) for k,v in re.findall(r"pub const (\w+):u64=(\d+);",model)}!=actual:
        raise ValueError("native floor differs from Verus")
    return floors


def certified(archive,identity,recipient_verifier,service_verifier,image,*,stack_response_wire=False):
    floors=native(image,identity)
    epochs=host_exchange_envelope.certified(archive,identity,recipient_verifier,service_verifier,
                                           stack_response_wire=stack_response_wire)
    result={}
    for arm,epoch in epochs.items():
        path=archive/("counted-"+arm)
        trace=json.loads((path/"host-lifecycle.json").read_bytes())
        host=json.loads((path/"host.json").read_bytes())
        counts=host_birth_sweeps.exchange(trace,host)
        host_low=counts["between"]["bounds"][0]
        result[arm]=dict(recipient_epoch=epoch["recipient_epoch"],service_epoch=epoch["service_epoch"],
                         opening_birth=counts["opening_birth"],closing_birth=counts["closing_birth"],
                         host_measured_floor=host_low,recipient_abi_floor=floors[arm],
                         physical_conditional_floor=host_low+floors[arm])
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("archive","identity","recipient_verifier","service_verifier","image"):
        cli.add_argument(arg,type=Path)
    cli.add_argument("--stack-response-wire",action="store_true")
    print(json.dumps(certified(**vars(cli.parse_args())),indent=2))
