"""Bind the post-handshake opening to the enrolled private caller's approval and stdin calls."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_receipt_byte_order import ordered
from check_timed_poll import dominates
from compare_response_decoder import Image
from private_completion_hardware import pins

SOURCES = {
    "tee/nitro/examples/private-ingress-client/main.rs": "190333e0861d3e9021578a613db76c490391e183a1e15af06447f3360c9edbab",
    "tee/nitro/src/protocol.rs": "f3c161acce575821b6b4594ec047907794a9868a7a215690dcc86de18ff60ab6",
    "tee/boundary/src/effects.rs": "d79078006b87cdc307fef1ea67aae8fbf662758d0c7a8e2f7ebf2a989e50036b",
    "tee/boundary/src/client.rs": "e213629ada38a16382a341fb1d75546d2b888fba2030c3cd2656ccf1519c2e49",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(stage, caller):
    image = Image(caller,pins()["caller"])
    source = {}
    for name,digest in SOURCES.items():
        data=(stage/name).read_bytes()
        require(sha256(data).hexdigest()==digest,"changed staged caller source: "+name)
        source[name]=data.decode()
    main=source["tee/nitro/examples/private-ingress-client/main.rs"]
    protocol=source["tee/nitro/src/protocol.rs"]
    effects=source["tee/boundary/src/effects.rs"]
    client=source["tee/boundary/src/client.rs"]
    ordered(main,"protocol::connect_nitro(","stdin.read_exact(&mut input[64..])?","protocol::request(")
    ordered(protocol,"pub fn connect_nitro(","authority:crate::verify::NativeVerifier","connect_with(stream,policy,nonce,primitives)")
    ordered(effects,"match client::approve(","None=>return Report","(io,&first,48,","read_frame(io,&mut second,48)")
    ordered(client,"pub fn approve<","primitives.verify_evidence(","if result.is_err() { return None; }",
            "primitives.build_initiator(","handshake::initiate(")
    def body(entry, name):
        require(name in image.names[entry],"different caller symbol")
        return instructions(caller,image.names[entry],"t")

    main=body(0x18e4e0,"22private_ingress_client4main")
    connect=body(0x18d860,"13connect_nitro")
    effects=body(0x18bf40,"7effects7connect")
    require("6client7approve" in image.names[0x186f30],"different approval")
    require(effects[0x18c15b][1]=="call 186f30" and effects[0x18c160][1]=="cmpq $0xffffffffffffffff,0x98(%rsp)"
            and effects[0x18c169][1]=="je 18c2c0","different approval gate")
    require("9write_all" in image.names[0x18b590] and "10read_exact" in image.names[0x18b510],
            "different public flight I/O")
    writes=(0x18c1aa,0x18c1c9)
    reads=(0x18c206,0x18c23a)
    for pc in (*writes,*reads):
        require(effects[pc][1]==("call 18b590" if pc in writes else "call 18b510"),"different flight call")
        dominates(effects,pc,(0x18c15b,0x18c160))
        dominates(effects,pc,(0x18c169,0x18c16f))
    require(effects[0x18c18a][1]=="movl $0x30000000,0x98(%rsp)" and effects[0x18c19d][1]=="mov $0x4,%edx"
            and effects[0x18c1c1][1]=="mov $0x30,%edx","different first flight header or body length")
    flights=writes+reads
    for first,second in zip(flights,flights[1:]):
        dominates(effects,second,(first,effects[first][0]))
    require(connect[0x18d9a9][1]=="call 18bf40" and main[0x18ea6e][1]=="call 18d860","different public connect")
    require(main[0x18ea84][1]=="cmp $0x2,%r15b" and main[0x18ea88][1]=="je 18ea3d","different session gate")
    for pc,target,name in ((0x18ebf9,0x453430,"5stdin"),(0x18ec09,0x444150,"4lock"),
                           (0x18ec2d,0x4578d0,"10read_exact"),(0x18ec4f,0x457a40,"4read")):
        require(indirect_target(image,main[pc])==target and name in image.names[target],"different stdin operation")
        dominates(main,pc,(0x18ea6e,main[0x18ea6e][0]))
        dominates(main,pc,(0x18ea88,0x18ea8a))
    require(main[0x18ec28][1]=="mov $0x41,%edx" and main[0x18ec4a][1]=="mov $0x1,%edx"
            and main[0x18ecdd][1]=="call 18daa0","different input length or case")
    dominates(main,0x18ecdd,(0x18ec2d,main[0x18ec2d][0]))
    # A shortcut to a flight or a stdin call must not pass domination by
    # the approval or the returned public session.
    for routine,point,gate in ((effects,writes[0],(0x18c169,0x18c16f)),
                               (main,0x18ec2d,(0x18ea88,0x18ea8a))):
        broken=routine.copy()
        entry=min(broken)
        broken[entry]=(routine[entry][0],f"jmp {point:x}")
        try:
            dominates(broken,point,gate)
        except ValueError as error:
            require("unguarded call" in str(error),"unexpected caller-order control failure")
        else:
            raise ValueError("accepted a shortcut around the public gate")
    return dict(caller_sha256=pins()["caller"],sources=SOURCES,first_flight_writes=list(writes),
                second_flight_reads=list(reads),private_stdin_read=0x18ec2d,private_width=65)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage",type=Path)
    cli.add_argument("caller",type=Path)
    args=cli.parse_args()
    print(json.dumps(check(args.stage,args.caller),indent=2))
