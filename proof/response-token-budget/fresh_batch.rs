//! Execute one fresh source run per available finite-population input and retain every weight.
use crate::{fresh_publication as fresh,mixed_sizing as mixed,source_publication as raw};
use confined_boundary::{client::Primitives,composition::Handler,policy::Policy,prompt::Source};
use issued_outputs::RawPort;
use owned_application::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub enum Case { Unavailable, StartStopped, GrantRefused, MissingEndpoint, Cap, NotDue, Unreturned, Unpublished, Published }

pub open spec fn category(stage:Option<fresh::Stage>,returned:bool,length:Option<nat>)->Case {
    match stage {
        None=>Case::Unavailable,
        Some(s)=>match s {
            fresh::Stage::StartStopped=>Case::StartStopped,fresh::Stage::GrantRefused=>Case::GrantRefused,
            fresh::Stage::MissingEndpoint=>Case::MissingEndpoint,fresh::Stage::Cap(_)=>Case::Cap,
            fresh::Stage::NotDue=>Case::NotDue,
            fresh::Stage::Issued=>if !returned{Case::Unreturned}else if length.is_none(){Case::Unpublished}else{Case::Published},
        }
    }
}

pub struct Result {
    pub issued:Option<(mixed::Issued<(),()>,mixed::Status)>,
    pub accept:bool,
    pub class:Ghost<Case>,pub stage:Ghost<Option<fresh::Stage>>,
    pub raw_length:Ghost<Option<nat>>,
    pub row:Ghost<Option<joint_environment::Round<mixed::View>>>,
}

impl Result {
    pub open spec fn valid(self)->bool {
        &&& self.class@==category(self.stage@,self.row@.is_some(),self.raw_length@)
        &&& !(self.class@ is MissingEndpoint) && !(self.class@ is Unreturned)
        &&& self.accept==fresh::vote(self.issued)
        &&& self.accept==self.raw_length@.is_some()
        &&& self.accept==(self.class@ is Published)
        &&& self.raw_length@ matches Some(n) ==> 26<=n<=314
        &&& self.row@.is_some()==(self.issued matches Some((_,mixed::Status::Returned(..))))
        &&& self.row@.is_some()==(self.class@ is Published || self.class@ is Unpublished)
        &&& self.row@ matches Some(r) ==> ({
            &&& r.public.0==mixed::Action::Submit(0,true,4)
            &&& self.issued.unwrap().1 matches mixed::Status::Returned(v,_) && r.public.1==mixed::value(v)
        })
    }
}

pub struct Input<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,T:Source> {
    pub game:G,pub route:R,pub handler:Selected<'a,X,F>,pub checker:C,pub policy:Policy<'p>,pub nonce:[u8;32],pub source:T,
}
impl<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,T:Source> Input<'p,'a,C,G,R,X,F,T> {
    pub open spec fn ready(self)->bool {self.game.sent().len()==0 && self.route.configured() && self.handler.ready()}
}

pub struct Entry<Z,V> {pub setup:Z,pub weight:u64,pub value:V}

pub fn run<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,T:Source>(
    input:Option<Input<'p,'a,C,G,R,X,F,T>>)->(result:Result)
    requires input matches Some(p) ==> p.ready(),crate::budget::table_bound(),
    ensures result.valid(),(result.class@ is Unavailable)==input.is_none(),
{
    match input {
        None=>Result{issued:None,accept:false,stage:Ghost(None),class:Ghost(Case::Unavailable),raw_length:Ghost(None),row:Ghost(None)},
        Some(p)=>{
            let out=fresh::run(p.game,p.route,p.handler,p.checker,p.policy,p.nonce,p.source);
            let accept=fresh::public_test(&out.issued);
            let ghost length=match out.trace@ {Some(e)=>raw::raw_length(e,0),None=>None};
            let ghost row=match out.trace@ {Some(e)=>Some(e.row()),None=>None};
            let ghost stage=Some(out.stage);
            let ghost class=category(stage,row.is_some(),length);
            Result{issued:out.issued,accept,stage:Ghost(stage),class:Ghost(class),raw_length:Ghost(length),row:Ghost(row)}
        },
    }
}

/// The result order is reversed because each owned input is popped exactly once.
/// Setup, weight, and absence all follow the corresponding input index.
pub fn batch<'p,'a,Z,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,T:Source>(
    mut inputs:Vec<Entry<Z,Option<Input<'p,'a,C,G,R,X,F,T>>>>)->(out:Vec<Entry<Z,Result>>)
    requires crate::budget::table_bound(),
        forall|i:int|0<=i<inputs.len() ==> ((#[trigger] inputs@[i]).value matches Some(p) ==> p.ready()),
    ensures out.len()==inputs.len(),forall|i:int|0<=i<out.len() ==> ({
        let r=#[trigger] out@[i];let p=inputs@[inputs.len()-1-i];
        &&& r.setup==p.setup && r.weight==p.weight && r.value.valid()
        &&& (r.value.class@ is Unavailable)==p.value.is_none()
    }),
{
    let ghost original=inputs@;
    let mut out:Vec<Entry<Z,Result>>=Vec::new();
    while inputs.len()>0
        invariant crate::budget::table_bound(),inputs.len()+out.len()==original.len(),inputs@==original.take(inputs.len() as int),
            forall|i:int|0<=i<original.len() ==> ((#[trigger] original[i]).value matches Some(p) ==> p.ready()),
            forall|i:int|0<=i<out.len() ==> ({
                let r=#[trigger] out@[i];let p=original[original.len()-1-i];
                &&& r.setup==p.setup && r.weight==p.weight && r.value.valid()
                &&& (r.value.class@ is Unavailable)==p.value.is_none()
            }),
        decreases inputs.len(),
    {
        let ghost prior=inputs@;
        let entry=inputs.pop().unwrap();
        proof {
            assert(entry==original[prior.len()-1]);
            assert(inputs@ =~= original.take(inputs.len() as int));
        }
        let result=run(entry.value);
        out.push(Entry{setup:entry.setup,weight:entry.weight,value:result});
    }
    out
}

}
