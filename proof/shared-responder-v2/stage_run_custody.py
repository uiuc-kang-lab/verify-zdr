"""Carry the raw journal and the linear protected output through the existing V2 relay."""
import shutil

from check_issued_external import HERE, wire

once = wire.once
TRAIT = """
    type Entry;
    type Held;
    spec fn journal(&self)->Seq<Self::Entry>;
    spec fn held(&self)->Option<Self::Held>;
    spec fn deposit(entry:Self::Entry,value:Option<Self::Held>)->bool;
"""
DRAIN = """
    fn withdraw(&mut self)->(v:Option<Self::Held>)
        requires old(self).consistent(),
        ensures final(self).consistent(),v==old(self).held(),final(self).held().is_none(),
            final(self).journal()==old(self).journal(),final(self).LOG()==old(self).LOG();
"""
STEP = """final(self).journal()==old(self).journal().push(final(self).journal().last()),
            if wire_origin::deposited(out) {Self::deposit(final(self).journal().last(),final(self).held())}
            else {final(self).held()==old(self).held()}"""
TWO = "passage(old(self).oracle(),final(self).oracle(),"


def stage(work):
    work.mkdir(exist_ok=True)
    shutil.copyfile(wire.LAW,work/wire.LAW.name)
    shutil.copyfile(wire.PUBLIC,work/wire.PUBLIC.name)
    s = wire.SOURCE.read_text()
    s = once(s,"pub trait IssuedOracle {","pub trait IssuedOracle: Sized {"+TRAIT+DRAIN.replace("LOG","log"))
    s = once(s,"final(self).log()==old(self).log().push((at,*arg,out));",
             "final(self).log()==old(self).log().push((at,*arg,out)), "+STEP.replace("wire_origin::","")+";")
    s = once(s,"            result.1==match (arg,result.0)", "            "+TWO+"Some(result.0)),\n            result.1==match (arg,result.0)")
    s = once(s,"            old(self).schedule().eval(cmd)", "            final(self).oracle()==old(self).oracle(),\n            old(self).schedule().eval(cmd)")
    s = once(s,"        ensures r.valid(),r.log().len()==1","        ensures passage(game,r.oracle(),Some(r.log().last().2)),r.valid(),r.log().len()==1")
    s = once(s,"result.is_some()==(!stopped(old(self).log())",TWO+"match result {Some((_,a))=>Some(a),None=>None}),\n            result.is_some()==(!stopped(old(self).log())")
    s = once(s,"            id==if stopped(old(self).log())", "            final(self).oracle()==old(self).oracle(),\n            id==if stopped(old(self).log())")
    s = once(s,"r.is_some()==permitted(old(self).schedule()",TWO+"match r {Some((a,_))=>Some(a),None=>None}),\n            r.is_some()==permitted(old(self).schedule()")
    (work/"wire_origin.rs").write_text(s+"\nverus! {\n"+(HERE/"run_port.rs.in").read_text()+"}\n")
    s = wire.INPUTS.read_text()
    s = once(s,"pub trait Port {","pub trait Port {"+TRAIT+DRAIN.replace("LOG","events"))
    s = once(s,"final(self).events()==old(self).events().push((input.event(),out));",
             "final(self).events()==old(self).events().push((input.event(),out)), "+STEP+";")
    anchor="impl<G:Port> IssuedOracle for Adapter<G> {"
    s = once(s,anchor,anchor+"""
    type Entry=G::Entry;
    type Held=G::Held;
    open spec fn journal(&self)->Seq<Self::Entry> {self.lower().journal()}
    open spec fn held(&self)->Option<Self::Held> {self.lower().held()}
    open spec fn deposit(e:Self::Entry,v:Option<Self::Held>)->bool {G::deposit(e,v)}
    fn withdraw(&mut self)->(v:Option<Self::Held>) {
        let v=self.game.withdraw();
        assert(self.events()==old(self).events());
        assert forall|i:int| 0<=i<self.events().len() implies faithful((#[trigger] self.events()[i]).0)
            by { assert(old(self).events()[i]==self.events()[i]); }
        v
    }
""")
    s = once(s,"ensures adapter.log().len()==0,adapter.consistent()","ensures adapter.lower()==game,adapter.log().len()==0,adapter.consistent()")
    (work/"issued_inputs.rs").write_text(s)
    s = wire.OUTPUTS.read_text()
    s = once(s,"pub trait ProtectedSink {","""pub trait ProtectedSink {
    spec fn held(&self)->Option<Private>;
    fn withdraw(&mut self)->(v:Option<Private>)
        ensures v==old(self).held(),final(self).held().is_none(),final(self).entries()==old(self).entries();""")
    s = once(s,"ensures final(self).entries()==old(self).entries().push(value.value());",
             "ensures final(self).held()==Some(value),final(self).entries()==old(self).entries().push(value.value());")
    s = once(s,"ensures s.events().len()==0,s.consistent()","ensures s.events().len()==0,s.consistent(),s.raw()==game.sent(),s.held()==sink.held()")
    anchor="impl<G:RawPort,S:ProtectedSink> Port for Replies<G,S> {"
    s = once(s,anchor,anchor+"""
    type Entry=(Event,Option<Reply>);
    type Held=Private;
    open spec fn journal(&self)->Seq<Self::Entry> {self.raw()}
    closed spec fn held(&self)->Option<Private> {self.sink.held()}
    open spec fn deposit(row:Self::Entry,v:Option<Private>)->bool {
        v matches Some(p) && p.fresh() && interpret(row.0,row.1).1==Some(p.value())
    }
    fn withdraw(&mut self)->(v:Option<Private>) {self.sink.withdraw()}
""")
    (work/"issued_outputs.rs").write_text(s+"\nverus! {\n"+(HERE/"run_inbox.rs.in").read_text()+"}\n")


def registered_application(path):
    s = path.read_text()
    extra = """
        wire_origin::passage(old(relay).oracle(),final(relay).oracle(),match out.0 {Some((_,a))=>Some(a),None=>None}),
        final(relay).oracle().held()==old(relay).oracle().held(),"""
    anchor = "let reply=relay.issue(challenge);"
    s = once(s,anchor,anchor+"""
    proof {
        issued_outputs::issued_public::history(relay);
        if let Some((_,a))=&reply {
            let row=relay.oracle().journal().last();
            assert(row.0.port==query_driver::Input::Context);
            assert(issued_outputs::view(*a)==issued_outputs::interpret(row.0,row.1).0);
            assert(!wire_origin::deposited(*a));
        }
    }""")
    start = "pub fn issue_epoch<"
    prefix,rest = s.split(start)
    rest = rest.replace("ensures final(relay).valid(),","ensures final(relay).valid(),"+extra,1)
    s = prefix+start+rest
    return s+"""
use wire_origin::IssuedOracle;
verus! {
impl IssuedEpoch {
    pub fn number(&self)->(id:usize) ensures id==self.context(), {self.context}
}
}
"""


def public_application(path):
    from check_issued_external import EPOCH
    s = once(path.read_text(),EPOCH.read_text(),"""
use confined_boundary::{offer as service_offer, preimage, server};
use issued_inputs::Adapter as GameAdapter;
use issued_outputs::{ProtectedSink, RawPort, Replies};
use wire_origin::{Answer as GameAnswer, Relay};
use external_continuation::{issue_epoch,IssuedEpoch};
""")
    s = once(s,"let id=profile.epoch.context;","let id=profile.epoch.number();")
    # Share one validated epoch between both continuations. Recover the
    # original handle if the public-model profile does not match.
    first = "    let Some(offer)=service_offer::decode(body)"
    last = "    (reply,Some(ModelEpoch{epoch,model,deployment:Ghost(*deployment)}))"
    body = s[s.index(first):s.index(last)+len(last)]
    helper = """
verus! {
pub open spec fn profile_matches<D:Digest>(w:Seq<u8>,d:[[u8;32];4],m:PublicModel<D>)->bool {
    &&& service_offer::valid(w) && m.approval()==d@[1]@
    &&& service_offer::word(w,164)==model::MAX_INPUT+8 && service_offer::word(w,168)==model::MAX_OUTPUT
    &&& w.subrange(36,164)==d@[0]@+d@[1]@+d@[2]@+d@[3]@
}
pub fn select_profile<'m,'w,D:Digest>(epoch:IssuedEpoch,body:&[u8],deployment:&[[u8;32];4],model:&'m PublicModel<'w,D>)
    ->(out:Result<ModelEpoch<'m,'w,D>,IssuedEpoch>)
    requires model.valid(),epoch.offer()==body@,
    ensures out.is_ok()==profile_matches::<D>(body@,*deployment,*model),
        match out {Ok(s)=>s.selected() && s.deployment()==*deployment && s.model()==*model && s.epoch()==epoch,
                   Err(e)=>e==epoch},
{
""" + body.replace("return (reply,None);","return Err(epoch);").replace(last,"    Ok(ModelEpoch{epoch,model,deployment:Ghost(*deployment)})") + """
}
impl<D:Digest> ModelEpoch<'_,'_,D> {
    pub fn into_epoch(self)->(e:IssuedEpoch) ensures e==self.epoch(), { self.epoch }
}
}
"""
    s = s.replace("usable_settings::<P>", "external_continuation::usable_settings::<P>")
    return once(s,body,"    let selected=match select_profile(epoch,body,deployment,model) {Ok(m)=>Some(m),Err(_)=>None};\n    (reply,selected)")+helper
