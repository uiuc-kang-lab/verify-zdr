"""Replay the checked V2 dispatcher and expose the original client's pre-Noise decision."""
import shutil

import check_run_custody as parent

HERE = parent.HERE
once = parent.reg.wire.once
RECEIPT = HERE/"run-custody-evidence.json"


def client_prefix(path):
    s = path.read_text().split("pub fn approve<P: Primitives>")[1]
    begin = s.index("    let offer = match offer::decode(encoded)")
    cut = s.index("    let state = match primitives.build_initiator")
    tail = s[cut:s.index("    proof {\n",cut)]
    if tail != """    let state = match primitives.build_initiator(&offer.key, &binding) {
        Some(s) => s, None => return None,
    };
    let state = match handshake::initiate(state, first) { Some(s) => s, None => return None };
""":
        raise ValueError("different client transition after approval")
    facts = s[s.index("    proof {\n",cut):s.index("    Some(Accepted")]
    return """use confined_boundary::{client::{self,Approval,Primitives},offer,policy,preimage,same_digest};
use vstd::prelude::*;
verus! {
pub fn check<P:Primitives>(primitives:&mut P,expected:policy::Policy,nonce:&[u8;32],encoded:&[u8])->(out:Option<Approval>)
    ensures out matches Some(a) ==> client::approval_matches::<P>(expected,encoded@,nonce,a),
{
"""+s[begin:cut].replace("assert(approved_claims(", "assert(client::approved_claims(")+facts+"""    Some(Approval{key:offer.key,binding,deployment:offer.deployment,max_request:offer.max_request,max_response:offer.max_response,claims})
}
}
"""


def stage(work):
    receipt = parent.reg.receipt(RECEIPT,"bbd3389542be33dffa0ee04a50c27c38f99e36ab2d5e85c61f2088e6f25e5039")
    _,entries,hashes = parent.stage(work)
    if hashes!=receipt["staged_sha256"]:
        raise ValueError("different parent proof graph")
    paths = {n:p for n,(p,_) in entries.items()}
    with paths["query_driver"].open("a") as f:
        f.write((HERE/"approved_schedule.rs.in").read_text())
    relay = paths["wire_origin"]
    s = relay.read_text()
    same = "final(self).schedule().owners()==old(self).schedule().owners(),"
    enrol = """final(self).schedule().owners()==match id {Some(_)=>old(self).schedule().owners().push(ctx),None=>old(self).schedule().owners()},
            id matches Some(i) ==> i==old(self).schedule().owners().len(),"""
    s = once(s,"old(self).schedule().eval(cmd)==", """final(self).schedule().owners()==query_driver::registrations(old(self).schedule().owners(),cmd,a),
            cmd is Attempt ==> (a matches Action::Enrolled(i) ==> i==old(self).schedule().owners().len()),
            old(self).schedule().eval(cmd)==""")
    s = once(s,"let a=self.driver.step(cmd);","proof {query_driver::owners_step(self.schedule(),cmd);}\n        let a=self.driver.step(cmd);")
    s = once(s,"r.valid(),r.log().len()==1","r.schedule().owners().len()==0,r.valid(),r.log().len()==1")
    s = once(s,"let a=r.driver.step(Command::Ask(Input::Start,0));","proof {query_driver::fresh_owners(epochs,attempts);query_driver::owners_step(r.schedule(),Command::Ask(Input::Start,0));}\n        let a=r.driver.step(Command::Ask(Input::Start,0));")
    s = once(s,"result.is_some()==(!stopped",same+"\n            result.is_some()==(!stopped")
    s = once(s,"id==if stopped(old(self).log())",enrol+"\n            id==if stopped(old(self).log())")
    s = once(s,"r.is_some()==permitted",same+"\n            r.is_some()==permitted")
    for call in ["Command::Ask(Input::Context,id)","Command::Ask(ch,id)"]:
        anchor="let at=match self.driver.step("+call+")"
        s=once(s,anchor,"proof {query_driver::owners_step(self.schedule(),"+call+");}\n        "+anchor)
    relay.write_text(s)
    app = paths["external_continuation"]
    app.write_text(once(app.read_text(),"ensures final(relay).valid(),\n        wire_origin::passage",
                        "ensures final(relay).valid(),final(relay).schedule().owners()==old(relay).schedule().owners(),\n        wire_origin::passage"))
    run=paths["run_custody"]
    route=run.with_name("run_route.rs.in")
    s=route.read_text()
    s=once(s,"ensures final(r).valid(),final(r).oracle().held()", "ensures final(r).schedule().owners()==old(r).schedule().owners(),final(r).valid(),final(r).oracle().held()")
    s=once(s,"ensures s.valid(),s.route()==route","ensures s.relay().schedule().owners().len()==0,s.relay().log()[0].0.channel==Input::Start,s.valid(),s.route()==route")
    marker="ensures final(self).valid(),final(self).route()==old(self).route(),final(self).setup()==old(self).setup(),"
    for method,prop in [("issue(&mut self",same),("traffic(&mut self",same),("enroll(&mut self",enrol.replace("match id","match out").replace("id matches","out matches").replace("push(ctx)","push(id)"))]:
        at=s.index("pub fn "+method)
        pos=s.index(marker,at)+len(marker)
        s=s[:pos]+"\n            "+prop.replace(".schedule()",".relay().schedule()")+s[pos:]
    s=once(s,"&&& o==match (arg,a)",'''&&& at.channel==arg.port() && query_driver::lane(at)==id && query_driver::traffic(at.channel)
                    &&& old(self).relay().schedule().eval(query_driver::Command::Ask(at.channel,id)).1==query_driver::Action::Forward(at)
                    &&& o==match (arg,a)''')
    route.write_text(s)
    article=work/"approval"
    article.mkdir()
    (article/"client_prefix.rs").write_text(client_prefix(paths["confined_boundary"].with_name("client.rs")))
    for name in ("approved_first.rs","approval_book.rs"):
        shutil.copyfile(HERE/name,article/name)
    entries["approved_first"]=(article/"approved_first.rs",list(entries))
    return receipt,entries
