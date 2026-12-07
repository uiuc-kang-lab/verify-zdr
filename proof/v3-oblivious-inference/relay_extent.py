"""Bind an observed relay interruption to the signed enclave and both TCP/VSOCK streams."""
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
from types import FunctionType, SimpleNamespace

from replay_session import packets, read_frames

BASE = Path(__file__).resolve().parents[1]/"padded-x86-nitro"


def module_tools(work):
    prior = runpy.run_path(str(BASE/"replay_session.py"))
    return prior["observer"](work), prior["modules"].launch_key


def signed_module(offer_bytes, launch, work, tools):
    observer, launch_key = tools
    offer = work/"offer.bin"
    offer.write_bytes(offer_bytes)
    module = subprocess.check_output([observer,offer]).decode("ascii")
    if launch_key(module,True) != launch_key(launch["EnclaveID"],False):
        raise ValueError("signed module differs from addressed launch")
    return module


def v3_transfers():
    route = runpy.run_path(str(BASE/"relay_session.py"))["transfers"]
    reader = SimpleNamespace(frames=lambda wire: packets(read_frames(wire)))
    return FunctionType(route.__code__,dict(route.__globals__,session=SimpleNamespace(returns=reader)))


def extent(archive,launch,forwarded_limit):
    cid=launch["EnclaveCID"]
    split=forwarded_limit==0
    frames = read_frames((archive/"public-frames.bin").read_bytes())
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        module = signed_module(frames["offer"], launch, work, module_tools(work))
    transfers = v3_transfers()
    validated = transfers(archive,cid,forwarded_limit)
    for wrong_extent in ((1,36) if split else (36,)):
        try:
            transfers(archive,cid,wrong_extent)
        except ValueError as error:
            if str(error) != "relay bytes or EOF differ from the public exchange":
                raise
        else:
            raise ValueError("accepted incorrect forwarded receipt extent")
    earlier = sum(4+len(frames[k]) for k in ("challenge","first","request"))
    forwarded = sum(n for op,_,n in validated["client-to-service"] if op=="sendto") - earlier
    if forwarded != forwarded_limit or len(frames["receipt"])+4 != 36:
        raise ValueError("unexpected receipt extents")
    result=dict(signed_module=module, enclave_cid=cid, client_receipt_wire_bytes=36,
                  vsock_accepted_receipt_bytes=forwarded, full_forwarding_control_rejected=True,
                  service_read_upper_bound_on_ordered_stream=forwarded, service_confirmed_on_return=False)
    if split:
        timing = json.loads((archive/"half-close.json").read_bytes())
        anchor, target, start, end, response = (timing[k] for k in (
            "request_send_return_ns", "target_ns", "shutdown_start_ns",
            "shutdown_return_ns", "response_forward_start_ns"))
        if (any(type(x) is not int for x in (anchor,target,start,end,response)) or
                anchor < 0 or target != anchor + 180_500_000_000 or not target <= start <= end <= response):
            raise ValueError("invalid proxy half-close timing")
        result["one_forwarded_byte_control_rejected"] = True
        result["proxy_shutdown_after_request_send_ns"] = [start-anchor,end-anchor]
        result["shutdown_return_to_response_forward_ns"] = response-end
    return result
