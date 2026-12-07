"""Run or verify the caller-epoch completion enrollment on public qualification inputs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_private_ingress_hardware import verify_profile,demand
from private_ingress_hardware import HERE, FIELDS as OLD_FIELDS, collect_profile
from recipient_pair_host import cpu_set

ARCHIVE=HERE/"private-completion-fixture"
FIELDS=[(side,name,154,154) if name=="request" else (side,name,16445,16445) if name=="response"
        else (side,name,lo,hi) for side,name,lo,hi in OLD_FIELDS]


def pins():
    return json.loads((ARCHIVE/"release.json").read_bytes())


def cooperative_pin(reserved):
    if reserved:
        from check_reserved_caller import CALLER
        return CALLER
    from caller_ready_control import enrollment
    return enrollment()["caller_sha256"]


def collect(service,guest,caller,out,cpus,fixture,*,fixed_relay=False,prepared_caller=False,input_at_proxy=False,receipt_cuts=False,serial_service=False,response_prefix_cut=False,native_serial_service=False,count_detached=False,native_outer=False,input_after_handshake=False,random_fixture_at_opening=False,preconnect_service=False,caller_ready=False,reserved_caller=False,joined_service=False):
    if reserved_caller:
        caller_ready=True
    if random_fixture_at_opening:
        if fixture is not None:
            raise ValueError("random fixture cannot have a preselected arm")
        input_after_handshake = True
    if preconnect_service or caller_ready:
        input_after_handshake = True
    if input_after_handshake:
        count_detached = response_prefix_cut = True
    p=pins()
    if caller_ready:
        p["caller"] = cooperative_pin(reserved_caller)
    identity=json.loads((ARCHIVE/"guest-image.json").read_bytes())
    if joined_service:
        from joined_service_enrollment import release
        identity = release()["recipient"]
    else:
        demand(identity["image_sha256"]==p["eif"],"different guest enrollment")
    collect_profile(service,guest,caller,cpus,fixture,out,identity,p["caller"],p["origin"],FIELDS,export=True,
                    fixed_relay=fixed_relay or response_prefix_cut,prepared_caller=prepared_caller or input_at_proxy or receipt_cuts or response_prefix_cut or count_detached,
                    input_at_proxy=input_at_proxy or receipt_cuts or response_prefix_cut or count_detached,receipt_cuts=receipt_cuts or response_prefix_cut,
                    serial_service=serial_service,response_prefix_cut=response_prefix_cut,native_serial_service=native_serial_service,count_detached=count_detached,native_outer=native_outer,input_after_handshake=input_after_handshake,random_fixture_at_opening=random_fixture_at_opening,preconnect_service=preconnect_service,caller_ready=caller_ready,joined_service=joined_service)


def signed_action(run, name, offer_verifier, service_verifier, completion_verifier, *, joined_service=False):
    p=pins()
    host=json.loads((run/"host.json").read_bytes())
    if "caller_readiness" in host:
        from caller_ready_control import verify
        from check_reserved_caller import CALLER as RESERVED
        p["caller"] = cooperative_pin(host["caller_sha256"]==RESERVED)
        verify(host,run,p["caller"])
    if joined_service:
        from joined_service_enrollment import release
        p["eif"] = release()["recipient"]["image_sha256"]
    row=verify_profile(run,name,offer_verifier,service_verifier,ARCHIVE,p["eif"],p["origin"],
                       p["offer_verifier"],p["caller"],FIELDS,joined_service=joined_service)
    demand(sha256(completion_verifier.read_bytes()).hexdigest()==p["completion_verifier"],"different completion verifier")
    src=(run/"caller-public-evidence.bin").read_bytes()
    demand(96<len(src)<=96+16384,"bad public evidence")
    challenge,epoch,service,doc=src[:32],src[32:64],src[64:96],src[96:]
    upstream=(run/"service-challenge.bin").read_bytes()
    offer=(run/"service-offer.bin").read_bytes()
    expected=sha256(b"fv-zdr/recipient-slots/service-offer/v1\0"+upstream+len(offer).to_bytes(4,"big")+offer).digest()
    demand(service==expected,"different upstream transcript at completion")
    at=host["completion_observed_at"]
    demand(type(at) is int and host["offer_observed_at"]<=at,"invalid completion time")
    pcrs=host["recipient"]["Measurements"]
    args=[completion_verifier,*[pcrs[f"PCR{i}"] for i in range(3)],challenge.hex(),epoch.hex(),str(at),
          upstream.hex(),run/"service-offer.bin"]
    quote=json.loads(subprocess.check_output(args,input=doc))
    demand(quote["signed_module_id"]==row["origin_module"] and
           quote["challenge"]==challenge.hex() and quote["epoch"]==epoch.hex(),"wrong completing guest or caller action")
    if "public_challenge" in host:
        demand(host["public_challenge"]==quote["challenge"],"completion differs from retained launcher challenge")
    for index in (1,4,5,7):
        wrong=args.copy()
        wrong[index]=("1" if wrong[index][0]=="0" else "0")+wrong[index][1:]
        demand(subprocess.run(wrong,input=doc,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode!=0,
               "substituted completion accepted")
    return dict(row,completion=quote,service_transcript_sha256=service.hex(),public_evidence_sha256=sha256(src).hexdigest())


def both(root,offer,service,completion,*,joined_service=False):
    rows=[signed_action(root/role,role,offer,service,completion,joined_service=joined_service) for role in ("admitted","refused")]
    demand(len({r[k] for r in rows for k in ("origin_module","service_module")})==4,"reused signed guest identity")
    for key in ("epoch","challenge"):
        demand(rows[0]["completion"][key]!=rows[1]["completion"][key],"reused caller action")
    for key in ("ingress_wire_sha256","public_evidence_sha256","service_transcript_sha256"):
        demand(rows[0][key]!=rows[1][key],"reused qualification transcript")
    for i,name in enumerate(("admitted","refused")):
        run=root/name
        other=root/("refused","admitted")[i]
        src=(run/"caller-public-evidence.bin").read_bytes()
        quote=rows[i]["completion"]
        if joined_service:
            from joined_service_enrollment import release
            pcrs=release()["recipient"]["pcrs"]
        else:
            pcrs=json.loads((ARCHIVE/"guest-image.json").read_bytes())["pcrs"]
        # An independently valid upstream offer and challenge from the other
        # action must also fail, even though both use the same service PCRs.
        args=[completion,*[pcrs[f"PCR{k}"] for k in range(3)],quote["challenge"],quote["epoch"],
              str(quote["verification_time"]),(other/"service-challenge.bin").read_bytes().hex(),other/"service-offer.bin"]
        demand(subprocess.run(args,input=src[96:],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode!=0,
               "valid offer from another action accepted")
    if root.resolve()==ARCHIVE.resolve():
        expected=json.loads((ARCHIVE/"wire-digests.json").read_bytes())
        actual={row["public_synthetic_fixture"]:{key:row[key] for key in ("ingress_wire_sha256","public_evidence_sha256")}
                for row in rows}
        demand(actual==expected,"archived ciphertext or caller evidence changed")
    return rows


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    subs=cli.add_subparsers(dest="operation",required=True)
    c=subs.add_parser("collect")
    for key in ("service","guest","caller","out"):
        c.add_argument(key,type=Path)
    c.add_argument("--extra-cpus",type=cpu_set,required=True)
    selection=c.add_mutually_exclusive_group(required=True)
    selection.add_argument("--fixture",choices=("admitted","refused"))
    selection.add_argument("--random-fixture-at-opening",action="store_true",
                           help="draw the public synthetic arm after the handshake opening marker; implies --input-after-handshake")
    c.add_argument("--joined-service",action="store_true",help="use the enrolled join-before-seal service and its matching origin")
    c.add_argument("--reserved-caller",action="store_true",help="use the caller with public buffer reservation before readiness")
    c.add_argument("--caller-ready",action="store_true",help="require the separately enrolled caller to confirm readiness before opening stdin")
    c.add_argument("--preconnect-service",action="store_true",help="connect the service socket before opening the private input; implies --input-after-handshake")
    c.add_argument("--native-outer",action="store_true",help="forward the outer frames with the enrolled native byte loop")
    c.add_argument("--fixed-relay",action="store_true",help="forward each outer ingress frame one byte per socket operation")
    c.add_argument("--prepared-caller",action="store_true",help="finish detached caller startup before provisioning the guests")
    c.add_argument("--input-after-handshake",action="store_true",help="withhold input until after forwarding the four public handshake flights and sampling the launcher and caller")
    c.add_argument("--input-at-proxy",action="store_true",help="prepare the caller and provision both guests before reading input at service proxy startup")
    c.add_argument("--receipt-cuts",action="store_true",help="record two public thread birth cuts around the signed completion, implies --input-at-proxy")
    c.add_argument("--native-serial-service",action="store_true",help="forward inner frames with the enrolled native byte loop")
    c.add_argument("--serial-service",action="store_true",help="forward the inner service flights sequentially on the proxy thread")
    c.add_argument("--response-prefix-cut",action="store_true",help="also sample before the last request byte and after the first response byte; implies receipt cuts and fixed relay")
    c.add_argument("--count-detached",action="store_true",help="measure user instructions of the ready caller wrapper and future descendants; implies --input-at-proxy")
    v=subs.add_parser("verify")
    for key in ("offer","service","completion"):
        v.add_argument(key,type=Path)
    v.add_argument("--joined-service",action="store_true",help="require the joined-service and matching recipient measurements")
    v.add_argument("--archive",type=Path,default=ARCHIVE)
    a=cli.parse_args()
    if a.operation=="collect":
        collect(a.service,a.guest,a.caller,a.out,a.extra_cpus,a.fixture,fixed_relay=a.fixed_relay,prepared_caller=a.prepared_caller,input_at_proxy=a.input_at_proxy,receipt_cuts=a.receipt_cuts,serial_service=a.serial_service,response_prefix_cut=a.response_prefix_cut,native_serial_service=a.native_serial_service,count_detached=a.count_detached,native_outer=a.native_outer,input_after_handshake=a.input_after_handshake,random_fixture_at_opening=a.random_fixture_at_opening,preconnect_service=a.preconnect_service,caller_ready=a.caller_ready,reserved_caller=a.reserved_caller,joined_service=a.joined_service)
    else:
        print(json.dumps(both(a.archive,a.offer,a.service,a.completion,joined_service=a.joined_service),indent=2))
