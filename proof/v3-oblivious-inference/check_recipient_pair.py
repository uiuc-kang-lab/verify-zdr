"""Verify fresh, addressed Nitro completion and the enrolled service's signed offer."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from canonical_candidate_profile import FIXED_READER_RECIPIENT, candidate, supervised_evidence
from relay_extent import module_tools,signed_module
from replay_session import VERIFIER

RECIPIENT_VERIFIER="84495880bc4e011a2034bc6972eb974c0684ec455f1fd7cd45d1251b976f1fb5"


SERVICE_BOUND_VERIFIER="23142dba07e89d1915237108aed0d0bae157247341b951dbe0a15ded693a3221"


def epoch(value):
    match=re.fullmatch(r"(i-[0-9a-f]+)-enc([0-9a-f]{1,16})",value)
    if not match:
        raise ValueError("invalid Nitro module ID")
    return match[1],int(match[2],16)


def validate_pair_host(r,base,pcrs):
    from recipient_pair_host import cpu_set
    if (r.get("error") is not None or r["remaining_enclaves"]!=[]
            or r["initial_online"]!=r["final_online"] or r["initial_cpu_pool"]!=r["final_cpu_pool"]
            or r["initial_small_hugepages"]!=r["final_small_hugepages"]):
        raise ValueError("incomplete two-enclave run or resource restoration")
    for role,expected in (("service",base),("recipient",pcrs)):
        e=r[role]
        if (e["Flags"]!="NONE" or e["State"]!="RUNNING" or e["NumberOfCPUs"]!=2
                or len(set(e["CPUIDs"]))!=2 or any(e["Measurements"].get(k)!=v for k,v in expected.items())):
            raise ValueError("different launch flags, measurements or resources")
    s,g=r["service"],r["recipient"]
    if (s["MemoryMiB"]!=4620 or g["MemoryMiB"]<=0 or set(s["CPUIDs"])!=cpu_set(r["initial_cpu_pool"])
            or set(g["CPUIDs"])&set(s["CPUIDs"]) or s["EnclaveCID"]==g["EnclaveCID"]
            or epoch(s["EnclaveID"])==epoch(g["EnclaveID"]) or epoch(s["EnclaveID"])[0]!=epoch(g["EnclaveID"])[0]):
        raise ValueError("expected distinct service and recipient epochs on the recorded host")


def verify_enrolled_service(service_verifier,challenge,offered,offer,launch,*,require_limit,joined_service=False):
    from joined_service_enrollment import service_profile
    service,policy_pin=service_profile(joined_service)
    base=service["image"]["pcrs"]
    if hashlib.sha256(service_verifier.read_bytes()).hexdigest()!=VERIFIER:
        raise ValueError("different service offer verifier")
    with tempfile.TemporaryDirectory() as temporary:
        work=Path(temporary)
        policy=work/"policy.json"
        policy.write_text(json.dumps({"manifest":service["manifest"],**{k.lower():v for k,v in base.items()}},indent=2)+"\n")
        if hashlib.sha256(policy.read_bytes()).hexdigest()!=policy_pin:
            raise ValueError("different enrolled client policy")
        approval=json.loads(subprocess.check_output([service_verifier,policy,challenge.hex(),str(offered)],input=offer))
        if require_limit and approval["max_response_bytes"]!=16:
            raise ValueError("different signed response limit for the enrolled framed client")
        peer=signed_module(offer,launch,work,module_tools(work))
    return approval,peer


def check(run,identity,recipient_verifier,service_verifier,*,expected_request=None,stack_response_wire=False):
    from recipient_pair_host import receipt_version
    r=json.loads((run/"host.json").read_bytes())
    enrollment=json.loads(identity.read_bytes())
    version=receipt_version(enrollment,stack_response_wire=stack_response_wire)
    if json.loads((run/"guest-image.json").read_bytes())!=enrollment:
        raise ValueError("different enrolled recipient image")
    allowed=(SERVICE_BOUND_VERIFIER,) if version==2 else (RECIPIENT_VERIFIER,SERVICE_BOUND_VERIFIER)
    if hashlib.sha256(recipient_verifier.read_bytes()).hexdigest() not in allowed:
        raise ValueError("different recipient verifier")
    service=supervised_evidence(FIXED_READER_RECIPIENT)
    pcrs=enrollment["pcrs"]
    base=service["image"]["pcrs"]
    validate_pair_host(r,base,pcrs)
    public=bytes.fromhex(r["public_challenge"])
    sel=r["selector"]
    if expected_request is not None and (public,sel)!=expected_request:
        raise ValueError("receipt differs from the caller challenge or selector")
    at=r["completion_observed_at"]
    offered=r["offer_observed_at"]
    if (len(public)!=32 or type(sel) is not int or sel not in (0,1) or type(at) is not int or
            type(offered) is not int or not 0<offered<=at):
        raise ValueError("invalid public fixture, challenge or host observation times")
    s,g=r["service"],r["recipient"]
    doc=(run/"completion.cose").read_bytes()
    challenge=(run/"service-challenge.bin").read_bytes()
    offer=(run/"service-offer.bin").read_bytes()
    with tempfile.TemporaryDirectory() as directory:
        # Supply the exact archived bytes to both independent verifiers.
        frozen=Path(directory)/"service-offer.bin"
        frozen.write_bytes(offer)
        transcript=[challenge.hex(),frozen] if version==2 else []
        receipt=json.loads(subprocess.check_output([recipient_verifier,*[pcrs[f"PCR{i}"] for i in range(3)],
                    public.hex(),str(sel),str(at),*transcript],input=doc))
    if epoch(receipt["signed_module_id"])!=epoch(g["EnclaveID"]):
        raise ValueError("signed recipient differs from addressed launch")
    approval,peer=verify_enrolled_service(service_verifier,challenge,offered,offer,s,require_limit=version==2)
    result=dict(selector=sel,public_challenge=receipt["challenge"],service_challenge=approval["challenge"],
                service_epoch=peer,recipient_epoch=receipt["signed_module_id"],
                recipient_pcrs=pcrs,service_policy_sha256=approval["policy_sha256"],
                service_offer_sha256=approval["offer_sha256"],completion_sha256=hashlib.sha256(doc).hexdigest(),
                completion_observed_at=at,signed_completion_time_ms=receipt["signed_timestamp_ms"],
                same_machine=True,independent_service_enclave=True,service_epoch_association=("signed-service-challenge-and-offer" if version==2 else "host-reported"),
                recipient_epoch_binding=("signed-challenge-public-fixture-and-service-transcript" if version==2 else "signed-challenge-and-public-fixture"),
                origin_recipient_share_measured_guest=True)
    if version==2:
        result["service_transcript_sha256"]=hashlib.sha256(
            b"fv-zdr/recipient-slots/service-offer/v1\0"+challenge+len(offer).to_bytes(4,"big")+offer).hexdigest()
    return result


def distinct_runs(admitted,refused):
    if ([admitted["selector"],refused["selector"]]!=[0,1]
            or admitted["public_challenge"]==refused["public_challenge"]
            or admitted["service_challenge"]==refused["service_challenge"]
            or len({epoch(arm[key]) for arm in (admitted,refused)
                    for key in ("recipient_epoch","service_epoch")})!=4):
        raise ValueError("expected distinct challenges and four distinct signed Nitro epochs")


def check_pair(directory,identity,recipient_verifier,service_verifier,*,stack_response_wire=False):
    arms={name:check(directory/name,identity,recipient_verifier,service_verifier,stack_response_wire=stack_response_wire)
          for name in ("admitted","refused")}
    distinct_runs(arms["admitted"],arms["refused"])
    return arms


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("run","identity","recipient_verifier","service_verifier"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--pair",action="store_true",help="validate both public fixtures and their distinct signed epochs")
    from recipient_pair_host import public_nonce
    cli.add_argument("--challenge",type=public_nonce,help="original challenge retained by the relying party")
    cli.add_argument("--selector",type=int,choices=(0,1),help="original public fixture selector")
    cli.add_argument("--stack-response-wire",action="store_true",help="require the inline response-buffer enrollment")
    args=cli.parse_args()
    expected=None
    if args.challenge is not None or args.selector is not None:
        if args.challenge is None or args.selector is None or args.pair:
            cli.error("supply --challenge and --selector together for a single receipt")
        expected=(args.challenge,args.selector)
    inputs=(args.run,args.identity,args.recipient_verifier,args.service_verifier)
    options=dict(stack_response_wire=args.stack_response_wire)
    result=check_pair(*inputs,**options) if args.pair else check(*inputs,expected_request=expected,**options)
    print(json.dumps(result,indent=2))
