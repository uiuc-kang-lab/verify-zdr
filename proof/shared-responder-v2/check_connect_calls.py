"""Verify the completed-call trace of the selected effects::connect body, including error exits."""
import hashlib
import os
import re
from pathlib import Path

import check_retained_wire as frame
import stage_retained_wire
import stage_client_stream

HERE=stage_client_stream.HERE
once=stage_client_stream.once
RECEIPT=HERE/"retained-wire-evidence.json"


def annotate(s):
    start=s.index("pub fn connect<I:Io,P:client::Primitives>")
    stop=s.index("pub trait Hash",start)
    body=s[start:stop]
    contract="""    ensures client_trace::<P>(expected,nonce,old(offer_buffer)@.len() as nat,
            if report.events@.len()==2 {Some(report.events@[1].bytes())}else{None},
            match report.result {Ok(_)=>None,Err(e)=>Some(e)},final(io).log().skip(old(io).log().len() as int)),
        permitted_trace"""
    body=once(body,"    ensures permitted_trace",contract)
    body=once(body,"    let ghost base=", "    let ghost history=io.log();let ghost cap=offer_buffer@.len();let ghost pol=expected;\n    let ghost base=")
    # Keep the runtime match, call and return expressions. Only erased assertions are added.
    def witness(cut,end,first):
        return ("assert(client_cut::<P>(pol,nonce,cap,"+first+","+end
                +",io.log().skip(history.len() as int),ClientCut::"+cut+"));")
    err="Some(e)"
    early="if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }"
    a,b=body.split("    let length=match read_frame(io,offer_buffer")
    a=once(a,early,"if let Err(e)=emitted.result { proof {"+witness("Challenge(io.observed().skip(base.len() as int))",err,"None")+"} return Report {result:Err(e),events:Ghost(events)}; }")
    body=a+"    let ghost offer_start=io.received();\n    let length=match read_frame(io,offer_buffer"+b
    error="Err(e)=>return Report {result:Err(e),events:Ghost(events)}"
    def read_error(arg,proof):
        nonlocal body
        anchor=arg+" { Ok(n)=>n,"+error+" };"
        body=once(body,anchor,arg+" { Ok(n)=>n,Err(e)=>{proof {"+proof+"} return Report {result:Err(e),events:Ghost(events)};} };")
    read_error("read_frame(io,offer_buffer,176+16384)",
               "let w=io.received().skip(offer_start.len() as int);let ops=io.log().skip(history.len() as int);"
               "assert(ops.take(3) =~= committed(nonce@));assert(ops.skip(3) =~= reads(w,cap,16560,Err(e)));"+witness("Offer(w)",err,"None"))
    body=once(body,"    let mut first=", """    let ghost prefix=committed(nonce@)+complete_read(encoded);
    assert(io.log().skip(history.len() as int) =~= prefix);
    let ghost written=io.observed();let ghost five=io.log();
    let mut first=""")
    body=once(body,"None=>return Report {result:Err(Error::Protocol),events:Ghost(events)},",
              "None=>{proof {"+witness("Approval(encoded)","Some(Error::Protocol)","None")+"} return Report {result:Err(Error::Protocol),events:Ghost(events)};},")
    body=once(body,"    proof { client::accepted_binding","    assert(approved_flight::<P>(pol,nonce,encoded,first@));\n    proof { client::accepted_binding")
    body=once(body,early,"""if let Err(e)=emitted.result { proof {
        let ops=io.log().skip(history.len() as int);
        assert(ops.take(5) =~= prefix);
        assert(ops.skip(5) =~= io.log().skip(five.len() as int));
    """+witness("First(encoded,io.observed().skip(written.len() as int))",err,"Some(first@)")+"} return Report {result:Err(e),events:Ghost(events)}; }")
    body=once(body,"    let mut second=","    let ghost second_start=io.received();let ghost eight=io.log();\n    let mut second=")
    read_error("read_frame(io,&mut second,48)",
               "let w=io.received().skip(second_start.len() as int);let ops=io.log().skip(history.len() as int);"
               "assert(ops.take(8) =~= prefix+committed(first@));assert(ops.skip(8) =~= reads(w,48,48,Err(e)));"+witness("Second(encoded,w)",err,"Some(first@)"))
    body=once(body,"    match accepted.finish","    let ghost reply=second@.take(length as int);\n    assert(io.log().skip(history.len() as int) =~= (prefix+committed(first@))+complete_read(reply));\n    match accepted.finish")
    both=("    proof {"+witness("Finish(encoded,reply)","Some(Error::Protocol)","Some(first@)")
          +" if reply.len()==48 {"+witness("Finish(encoded,reply)","None","Some(first@)")+"}}\n")
    body=once(body,"    match accepted.finish",both+"    match accepted.finish")
    return s[:start]+(HERE/"connect_calls.rs.in").read_text()+body+s[stop:]


def stage(work):
    receipt=stage_client_stream.parent.parent.reg.receipt(RECEIPT,"63b68ae86e86f2d444c6507b745b970f1d85cc90a9133d46bf0e19e0d8c0759c")
    effects,_=stage_retained_wire.stage(work)
    if frame.source_tree(work/"src")!=receipt["staged_boundary_sha256"]:
        raise ValueError("different frame contract source")
    s=annotate(effects.read_text())
    s=once(s,"result==Err(Error::Io) && wire==h.take","result==Err(Error::Io) && wire.len()<=4 && wire==h.take")
    s=once(s,"result==Err(Error::Io) && wire==full.take","result==Err(Error::Io) && 4<=wire.len()<=full.len() && wire==full.take")
    effects.write_text(s)
    package=effects.parent
    # Compile exactly the same stream against the call-recording boundary.
    io=(HERE/"client_stream_io.rs").read_text()
    io=once(once(io,"use confined_boundary::offer;","use crate::offer;\nuse alloc::vec::Vec;"),"use wire_origin::Flight;","type Flight=[u8;48];")
    (package/"client_stream_io.rs").write_text(io)
    (package/"stream_projection.rs").write_bytes((HERE/"stream_projection.rs").read_bytes())
    with (package/"lib.rs").open("a") as lib:
        lib.write("\npub mod client_stream_io;\n#[cfg(verus_keep_ghost)] pub mod stream_projection;\n")
    client=effects.with_name("client.rs")
    client.write_text(once(client.read_text(),"Some(c) => c.valid() && c.approval()==self.approval()","Some(c) => second@.len()==48 && c.valid() && c.approval()==self.approval()"))
    return effects


def verify(work,rustc,verus):
    work.mkdir()
    stage(work)
    root=work/"src/lib.rs"
    flags=[verus,"--no-cheating","--rlimit","60","--triggers-mode","silent","--num-threads","3","--crate-name","confined_boundary","--crate-type","lib"]
    count=frame.base.strict([*flags,root],work)
    args=[rustc,"--crate-name","confined_boundary","--crate-type","lib","--edition=2021","-L",f"dependency={verus.parent}",
          "--extern",f"vstd={verus.parent}/libvstd.rlib","-Zunpretty=expanded"]
    sources=[frame.command([*args,p],work,os.environ|{"RUSTC_BOOTSTRAP":"1"}) for p in [frame.base.BOUNDARY/"lib.rs",root]]
    digests={}
    for name,pattern in [("connect",r"pub fn connect<I: Io,\s+P: client::Primitives>"),("finish",r"pub fn finish\(self, second: &\[u8\]\)")]:
        bodies=[]
        for source in sources:
            anchors=re.findall(pattern,source)
            if len(anchors)!=1:
                raise ValueError("ambiguous expanded client method "+name)
            bodies.append(frame.normalized_body(frame.expanded_body(source,anchors[0])))
        if bodies[0]!=bodies[1]:
            raise ValueError("different executable client body "+name)
        digests[name]=hashlib.sha256(bodies[0].encode()).hexdigest()
    return {"verified":count,"staged_boundary_sha256":frame.source_tree(work/"src"),"erased_bodies_sha256":digests}
