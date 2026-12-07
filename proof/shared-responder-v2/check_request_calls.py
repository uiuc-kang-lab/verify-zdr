"""Check the selected client's eight application I/O calls through each return."""
import hashlib
import os
import re
from pathlib import Path

import check_connect_calls as connect

frame = connect.frame
HERE = connect.HERE
once = connect.once


def annotate(s):
    start = s.index("pub fn request<I:Io,T:Transport,D:Hash>")
    stop = s.index("\n}\n", start)+3
    body = s[start:stop]
    body = once(body, "    ensures permitted_trace", """    ensures request_trace::<T,D>(report.events@,old(incoming)@.len(),session.approval().max_response,
            report.result,final(io).log().skip(old(io).log().len() as int)),
        report.result matches Ok((_,n)) ==> {
            let ct=final(incoming)@.take(n+16);let event=report.events@[0];
            &&& report.events@.len()==2 && event.bytes().len()==body.len()+25
            &&& event->Encrypted_plaintext==seq![1u8]+id@+body@
            &&& report.events@[1].bytes()==D::digest(ct)@
            &&& final(io).log().skip(old(io).log().len() as int)==(committed(event.bytes())+complete_read(ct))+committed(D::digest(ct)@)
            &&& exists|t:T| t.session()==session.transport().session() && t.transcript()==session.transport().transcript()
                && t.incoming(ct)==Some(final(plaintext)@.take(n as int))
        },
        permitted_trace""")
    body = once(body,"    let ghost base=", """    let ghost history=io.log();let ghost cap=incoming@.len();let ghost max=session.approval().max_response;
    let ghost base=""")
    def witness(cut, result):
        return ("assert(request_cut::<T,D>(events,cap,max,"+result+",io.log().skip(history.len() as int),RequestCut::"+cut+"));")
    a,b = body.split("    let ghost before=session.transport();")
    a = once(a, "        return Report", "        "+witness("BeforeSend","Err(Error::Protocol)")+"\n        return Report")
    body = a+"    let ghost before=session.transport();"+b
    send,rest = body.split("    let emitted=emit::<I,T>(io,&encrypted")
    send=once(send,"Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},",
                  "Err(e)=>{"+witness("BeforeSend","Err(Error::Channel(e))")+"return Report {result:Err(Error::Channel(e)),events:Ghost(events)};},")
    send+="""    assert(record@ =~= seq![1u8]+id@+body@);
    let ghost sent=encrypted@.take(n as int);
"""
    left,right=rest.split("    let n=match read_frame(io,incoming,61440+26)")
    fail="if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }"
    left=once(left,fail,"if let Err(e)=emitted.result {"+witness("Send(io.observed().skip(base.len() as int))","Err(e)")+"return Report {result:Err(e),events:Ghost(events)};}")
    left+="    let ghost received=io.received();let ghost three=io.log();\n"
    body=send+"    let emitted=emit::<I,T>(io,&encrypted"+left+"    let n=match read_frame(io,incoming,61440+26)"+right
    body=once(body,"Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)}", """Ok(n)=>n,Err(e)=>{
        proof {
            let ops=io.log().skip(history.len() as int);let w=io.received().skip(received.len() as int);
            assert(ops.take(3) =~= committed(sent));assert(ops.skip(3) =~= io.log().skip(three.len() as int));
            assert(ops.skip(3) =~= reads(w,cap,61466,Err(e)));
            assert(failed_read(w,cap,61466,Some(e),ops.skip(3)));
            """+witness("Read(w)","Err(e)")+"""
        } return Report {result:Err(e),events:Ghost(events)};
    }""")
    body=once(body,"    if n<26", """    let ghost ct=incoming@.take(n as int);
    assert(io.log().skip(history.len() as int) =~= committed(sent)+complete_read(ct));
    if n<26""")
    body=once(body,"n>maximum_response as usize+26 { return Report","n>maximum_response as usize+26 { "+witness("Open(ct)","Err(Error::Protocol)")+"return Report")
    body=once(body,"Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},",
              "Err(e)=>{"+witness("Open(ct)","Err(Error::Channel(e))")+"return Report {result:Err(Error::Channel(e)),events:Ghost(events)};},")
    body=once(body,"    let digest=D::sha256", "    let ghost five=io.log();let ghost start_receipt=io.observed();\n    let digest=D::sha256")
    body=once(body,fail,"""let ghost ops=io.log().skip(history.len() as int);
    assert(ops.take(5) =~= committed(sent)+complete_read(ct));
    assert(ops.skip(5) =~= io.log().skip(five.len() as int));
    if let Err(e)=emitted.result {"""+witness("Receipt(ct,io.observed().skip(start_receipt.len() as int))","Err(e)")+"return Report {result:Err(e),events:Ghost(events)};}")
    body=once(body,"    Report {result:Ok((code,n-16))", """    assert(ops =~= (committed(sent)+complete_read(ct))+committed(digest@));
    assert(response_state.incoming(ct)==Some(plaintext@.take(n-16)));
    """+witness("Receipt(ct,frame(digest@))","Ok((code,(n-16) as usize))")+"\n    Report {result:Ok((code,n-16))")
    return s[:start]+(HERE/"request_calls.rs.in").read_text()+body+s[stop:]


def stage(work, expected):
    effects=connect.stage(work)
    if frame.source_tree(work/"src")!=expected:
        raise ValueError("different completed-call boundary")
    effects.write_text(annotate(effects.read_text()))


def verify(work,rustc,verus,expected):
    work.mkdir()
    stage(work,expected)
    root=work/"src/lib.rs"
    flags=[verus,"--no-cheating","--rlimit","60","--triggers-mode","silent","--num-threads","3","--crate-name","confined_boundary","--crate-type","lib"]
    count=frame.base.strict([*flags,root],work)
    args=[rustc,"--crate-name","confined_boundary","--crate-type","lib","--edition=2021","-L",f"dependency={verus.parent}",
          "--extern",f"vstd={verus.parent}/libvstd.rlib","-Zunpretty=expanded"]
    bodies=[]
    for path in (frame.base.BOUNDARY/"lib.rs",root):
        expanded=frame.command([*args,path],work,os.environ|{"RUSTC_BOOTSTRAP":"1"})
        anchors=re.findall(r"pub fn request<I: Io,\s*T: Transport,\s*D: Hash>",expanded)
        if len(anchors)!=1:
            raise ValueError("ambiguous expanded application request")
        bodies.append(frame.normalized_body(frame.expanded_body(expanded,anchors[0])))
    if bodies[0]!=bodies[1]:
        raise ValueError("different executable effects::request")
    return {"verified":count,"staged_boundary_sha256":frame.source_tree(work/"src"),
            "erased_request_sha256":hashlib.sha256(bodies[0].encode()).hexdigest()}
