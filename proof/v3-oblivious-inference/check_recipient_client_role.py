"""Bind the direct framed client's genuine dispatch to both signed v2 fixture arms."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import stat
from tempfile import TemporaryDirectory

from canonical_candidate_profile import FIXED_READER_RECIPIENT, supervised_evidence
from check_cache import instructions
from check_genuine_frame import DIRECT_CLIENT
from check_recipient_completion_order import Routine, SERVICE_BOUND, check_body, output, require
from check_recipient_pair import check_pair
from check_wipe import block
from build_recipient_origin_eif import eif

ARCHIVE = Path(__file__).resolve().with_name("recipient-pair-v2-fixture")
CLIENT = "/opt/v3/nitro-framed-client"
ROLE = b"V3_TRUSTED_CLIENT_ROLE"


def members(image, pin, names):
    with image.open("rb", buffering=0) as stream:
        digest = sha256()
        for chunk in iter(lambda: stream.read(2**20), b""):
            digest.update(chunk)
        require(digest.hexdigest() == pin, "different enrolled EIF")
        stream.seek(0)
        header = eif.read_exact(stream, eif.HEADER_SIZE)
        offsets = eif.SECTION_TABLE.unpack_from(header, eif.HEADER_PREFIX.size)
        stream.seek(offsets[4])
        kind, flags, size = eif.SECTION.unpack(eif.read_exact(stream, eif.SECTION.size))
        start = stream.tell()
        require(kind == eif.RAMDISK and flags == 0 and start+size == image.stat().st_size,
                "expected final customer ramdisk")
        result = {}
        while stream.tell()<start+size:
            header = eif.read_exact(stream,110)
            require(header[:6]==b"070701" and eif.eif_payloads.FIELDS.fullmatch(header[6:]),"invalid customer newc")
            mode, width, length = (int(header[6+8*i:14+8*i],16) for i in (1,6,11))
            require(1<=length<=4096,"invalid customer pathname length")
            name = eif.eif_payloads.pathname(eif.read_exact(stream,length),stat.S_ISDIR(mode))
            stream.seek(-(110+length)%4,1)
            if name=="TRAILER!!!":
                break
            if name in names:
                require(name not in result and stat.S_ISREG(mode),"duplicate or non-regular selected member")
                result[name] = eif.read_exact(stream,width)
            else:
                stream.seek(width,1)
            stream.seek(-width%4,1)
        require(result.keys()==set(names),"missing enrolled customer member")
        return result


def symbols(path):
    return {name: (int(pc,16), int(size,16)) for pc,size,name in re.findall(
        r"^(\w+) (\w+) [tT] (.*)$", output("nm","-nSC",path), re.M)}


def relative_call(path, routine, pc, slot, name, syms):
    op, arg = routine.code[pc]
    require(op == "call" and arg.startswith("*") and f"# {slot:x} " in arg, "different indirect call")
    require(re.search(rf"^0*{slot:x}\s+\w+ R_X86_64_RELATIVE\s+{syms[name][0]:x}$",
                      output("readelf","-Wr",path),re.M), "different relocation target")


def text_literal(path, address, literal):
    segments = output("readelf","-lW",path)
    ro = re.search(r"LOAD\s+0x000000 0x0000000000000000 \S+ (0x\w+) \S+ R ", segments)
    require(ro and address+len(literal) <= int(ro[1],16), "literal outside identity-mapped read-only segment")
    with path.open("rb") as binary:
        binary.seek(address)
        require(binary.read(len(literal)) == literal, "different enrolled literal")


def dispatch(origin, client):
    syms = symbols(origin)
    body = Routine(origin,*syms["v3_recipient_origin::pipeline::acquire"])
    finish = syms["<v3_recipient_origin::relay::Relay>::finish"][0]
    sink, = (pc for pc,(op,args) in body.code.items() if op=="call" and args.startswith(f"{finish:x} "))
    good, = (pc for pc,(op,arg) in body.code.items() if (op,arg)==("movb","$0x0,(%rbx)"))
    require(body.reaches(body.entry,good) and not body.reaches(body.entry,good,sink),
            "successful acquisition tag bypasses the relay finish")
    # The result discriminant in the caller-provided object must be set on
    # every normal return, whether the role is admitted or refused.
    tagged = {pc for pc,(op,arg) in body.code.items() if op=="movb" and arg in ("$0x0,(%rbx)","$0x1,(%rbx)")}
    pending = [body.entry]
    seen = set()
    while pending:
        pc = pending.pop()
        if pc in seen or pc in tagged:
            continue
        seen.add(pc)
        require(body.code[pc][0]!="ret","acquisition returns without a result tag")
        pending.extend(body.edges[pc])

    for pc,op,args in [
        (0x1a40c0,"lea","-0xfbff5(%rip),%rsi"), (0x1a40cf,"mov","$0x1b,%edx"),
        (0x1a42ae,"lea","-0xfc173(%rip),%rsi"), (0x1a42b5,"lea","-0xfc164(%rip),%rcx"),
        (0x1a42bc,"mov","$0x16,%edx"), (0x1a42c1,"mov","$0x7,%r8d")]:
        body.instruction(pc-body.entry,op,args)
        require(not body.reaches(body.entry,sink,pc), "successful acquire bypasses role setup")
    for pc,slot,name in [
        (0x1a40d7,0x538460,"<std::sys::process::unix::common::Command>::new"),
        (0x1a40e0,0x5386c8,"<std::process::Command>::env_clear"),
        (0x1a42c7,0x538450,"<std::sys::process::env::CommandEnv>::set"),
        (0x1a4409,0x5386d0,"<std::process::Command>::spawn")]:
        relative_call(origin,body,pc,slot,name,syms)
        require(not body.reaches(body.entry,sink,pc), "successful acquire bypasses child command")
    text_literal(origin,0xa80d2,CLIENT.encode())
    text_literal(origin,0xa8142,ROLE)
    text_literal(origin,0xa8158,b"genuine")
    text_literal(client,0xadba7,ROLE)
    client_syms = symbols(client)
    main = Routine(client,*client_syms["nitro_framed_client::main"])
    relative_call(client,main,0xa79fb1,0xeab8a8,"std::env::var::inner",client_syms)
    code = instructions(client,"19nitro_framed_client4main","t")
    block(code,0xa79fa0,"""lea -0x9cc400(%rip),%rsi
lea 0x70(%rsp),%rdi
mov $0x16,%edx
call *0x4318f1(%rip)
mov 0x70(%rsp),%r14
test %r14,%r14
jne a7a04d
mov 0x80(%rsp),%rax
mov 0x88(%rsp),%rcx
cmp $0x5,%rcx
je a7a037
cmp $0x7,%rcx
jne a7a04d
mov $0x756e6567,%ecx
xor (%rax),%ecx
mov $0x656e6975,%edx
xor 0x3(%rax),%edx
or %ecx,%edx
jne a7a04d""")
    target = client_syms["nitro_framed_client::genuine_request"][0]
    block(code,0xa7a02d,f"call {target:x}")
    require(all(not op.startswith("j") for pc,(_,op) in code.items() if 0xa79ff4<=pc<0xa7a02d),
            "additional role branch before genuine_request")


def check(origin_eif, service_eif, recipient_verifier, service_verifier):
    identity = ARCHIVE/"guest-image.json"
    image = json.loads(identity.read_bytes())
    service = supervised_evidence(FIXED_READER_RECIPIENT)
    entry = image["entry"]
    origin = members(origin_eif,image["image_sha256"],["cmd","rootfs"+entry,"rootfs"+CLIENT,"rootfs/opt/v3/policy.json"])
    server = members(service_eif,service["image"]["image_sha256"],["cmd","rootfs/service"])
    policy = json.loads(origin["rootfs/opt/v3/policy.json"])
    service_sha = sha256(server["rootfs/service"]).hexdigest()
    require(server["cmd"]==b"/service\n" and origin["cmd"]==(entry+"\n").encode(),"different guest commands")
    require(service_sha==policy["manifest"]["executable_sha256"] and policy["manifest"]==service["manifest"]
            and all(policy[k.lower()]==v for k,v in service["image"]["pcrs"].items()),"different embedded service policy")
    with TemporaryDirectory() as d:
        launcher, client = Path(d)/"origin", Path(d)/"client"
        launcher.write_bytes(origin["rootfs"+entry])
        client.write_bytes(origin["rootfs"+CLIENT])
        require(sha256(launcher.read_bytes()).hexdigest()==SERVICE_BOUND and
                sha256(client.read_bytes()).hexdigest()==DIRECT_CLIENT,"different native executable")
        check_body(launcher,SERVICE_BOUND)
        dispatch(launcher,client)
        # Bypass outer hashes to confirm the semantic checks detect both changes.
        for source,other,offset,old,new,reason in [
            (launcher,client,0xa8158,b"genuine",b"GENUINE","different enrolled literal"),
            (client,launcher,0xa78fe2,b"genu",b"GENU","different instruction")]:
            data=source.read_bytes()
            require(data[offset:offset+len(old)]==old,"different semantic control location")
            changed=Path(d)/"changed"
            changed.write_bytes(data[:offset]+new+data[offset+len(old):])
            try:
                if source==launcher:
                    dispatch(changed,other)
                else:
                    dispatch(other,changed)
            except ValueError as error:
                require(reason in str(error),"unexpected semantic control failure")
            else:
                raise ValueError("altered genuine role dispatch accepted")
    arms = check_pair(ARCHIVE,identity,recipient_verifier,service_verifier)
    return dict(service_eif_sha256=service["image"]["image_sha256"],service_path="/service",service_sha256=service_sha,
                origin_eif_sha256=image["image_sha256"],origin_sha256=SERVICE_BOUND,client_path=CLIENT,
                client_sha256=DIRECT_CLIENT,client_role="genuine",genuine_request="0xa79270",
                signed_epochs={k:[v["service_epoch"],v["recipient_epoch"]] for k,v in arms.items()})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("origin_eif","service_eif","recipient_verifier","service_verifier"):
        parser.add_argument(name,type=Path)
    print(json.dumps(check(**vars(parser.parse_args())),indent=2))
