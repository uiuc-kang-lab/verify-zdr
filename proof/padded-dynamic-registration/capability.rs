//! Relate reached installation and subsequent dispatch to the original native one-use token.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use crate::{actors as a,addressed::Address,designation as d,dynamic as x,entry,interleaved as i,machine as m,registration as r,timed};
verus! {
pub open spec fn lookup(log:Seq<x::Entry>,id:nat)->Option<a::Config> decreases log.len(){
    if log.len()==0{None}else{match log.last(){x::Entry::Install(_,j,c) if j==id=>Some(c),_=>lookup(log.drop_last(),id)}}
}
pub open spec fn owner(c:a::Config,r:a::Config,id:nat)->bool{
    &&& c.parties.corrupt.contains_key(id) && c.parties.corrupt[id]==r.parties.corrupt[id]
    &&& forall|seen:Seq<a::Event>,cmd:a::Command|cmd.id==id ==> #[trigger] (c.encode)(seen,cmd)==(r.encode)(seen,cmd)
}
pub proof fn retained(base:a::Config,log:Seq<x::Entry>,id:nat)
    ensures lookup(log,id) matches Some(r) ==> owner(x::fold(base,log).0,r,id),decreases log.len(),
{
    if log.len()>0{retained(base,log.drop_last(),id);match log.last(){x::Entry::Install(_,_,_)=>{},x::Entry::Round(_)=>{}}}
}
pub fn install<P:Primitives,B,C>(start:entry::Started<P>,second:&[u8],id:[u8;8],body:&[u8],scratch:&mut[u8],wire:&mut[u8],
    Ghost(p):Ghost<x::Platform<P,B,C>>,s:&mut Ghost<x::State<B,C>>,Ghost(step):Ghost<r::Step>)->(out:Option<entry::Bound<P>>)
    requires entry::available(old(s)@.active,old(s)@.app.actor.1,start.addr(),start.owner()),
        entry::vacant(x::setup(p,old(s)@),old(s)@.app,start.addr()),start.addr().socket==start.owner(),x::corrupt(old(s)@,start.owner()),
    ensures out.is_none() ==> final(s)@==old(s)@,
        out matches Some(b) ==> {
            let r=b.registration();let previous=old(s)@;
            &&& r.eligible() && r.owner()==start.owner() && b.addr()==start.addr() && final(wire)@==x::request(r)
            &&& final(s)@==x::put(previous,start.addr(),start.owner(),r.config())
            &&& final(s)@.active==r.config() && r::waiting(r,final(s)@.app.actor.1)
            &&& lookup(final(s)@.log,r.owner())==Some(r.config()) && final(s)@.app.history==previous.app.history
        },
{
    let ghost prev=s@;let mut z:Ghost<i::Setup<B,C>>=Ghost(x::setup(p,prev));let mut app:Ghost<i::State<B,C>>=Ghost(prev.app);
    let b=entry::install(start,second,id,body,scratch,wire,&mut z,&mut app,Ghost(step))?;
    proof{let r=b.registration();r::same_install::<P>(r,prev.active,start.addr(),start.local(),step);
        *s=Ghost(x::put(prev,start.addr(),r.owner(),r.config()));
        assert(s@.log.drop_last() =~= prev.log);assert(app@==s@.app);}
    Some(b)
}
pub proof fn local_result(c:a::Config,r:a::Config,local:a::Local,cmd:a::Command)
    requires owner(c,r,cmd.id),r.parties.corrupt.contains_key(cmd.id),
    ensures ({let(n,v)=a::invoke(c,local,cmd);let(m,w)=a::invoke(r,local,cmd);
        n.saved==m.saved && n.inbox==m.inbox && v==w}),
{}
pub fn dispatch<D:Hash,P:Primitives,B,C>(token:&mut Option<entry::Bound<P>>,addr:Address,frame:&[u8],scratch:&mut[u8],dest:&mut[u8],
    Ghost(p):Ghost<x::Platform<P,B,C>>,s:&mut Ghost<x::State<B,C>>,Ghost(input):Ghost<x::Bytes>,Ghost(signal):Ghost<x::Bytes>)->(out:entry::Result)
    requires entry::matches(*old(token),addr) ==> ({
        let r=old(token).unwrap().registration();let st=old(s)@;let act=timed::Action::Extra(a::Command{id:r.owner(),data:frame@.skip(4)});
        &&& r.eligible() && r.config().parties.corrupt.contains_key(r.owner()) && r::waiting(r,st.app.actor.1)
        &&& lookup(st.log,r.owner())==Some(r.config()) && x::current(p.base.config,st) && x::corrupt(st,r.owner())
        &&& i::turn(x::setup(p,st),st.app)==Some((input,signal,act)) && x::task(p,st,input,signal,act)==x::Task::Application(i::Plan::Show)
    }),
    ensures (out is Refused)==!entry::matches(*old(token),addr),out is Refused ==> *final(token)==*old(token),
        !(out is Refused) ==> final(token).is_none(),!(out is Returned) ==> final(s)@==old(s)@,
        out matches entry::Result::Returned(n) ==> ({
            let r=old(token).unwrap().registration();let st=old(s)@;let v=final(s)@;let cmd=a::Command{id:r.owner(),data:frame@.skip(4)};
            let reply=(r.algorithm())(r.origin().parties.initial[r.owner()],r.request(),Some(final(dest)@.take(n as int)),(r.config().encode)(st.app.actor.1.seen,cmd));
            &&& v==x::receive::<D,_,_,_>(p,st,m::Event::Local) && x::current(p.base.config,v)
            &&& v.app.history.last().public==timed::Visible::Extra(a::Output::Ran(cmd,reply.out))
            &&& v.app.actor.1.saved==st.app.actor.1.saved.insert(r.owner(),r::spent(reply.next)) && v.app.actor.1.inbox==st.app.actor.1.inbox
        }),
{
    let Some(b)=token.as_ref() else{return entry::Result::Refused;};let at=b.address();
    if at.socket!=addr.socket || at.attempt!=addr.attempt || at.context!=addr.context{return entry::Result::Refused;}
    let g=token.take().unwrap();let ghost r=g.registration();let ghost st=s@;
    let Some(n)=entry::receive(g,frame,scratch,dest,Ghost(st.app.actor.1)) else{return entry::Result::Stopped;};
    proof{
        let cmd=a::Command{id:r.owner(),data:frame@.skip(4)};let z=x::setup(p,st);
        retained(p.base.config,st.log,r.owner());local_result(st.active,r.config(),st.app.actor.1,cmd);
        x::current_show::<D,_,_,_>(p,st,input,signal,timed::Action::Extra(cmd));
        *s=Ghost(x::show::<D,_,_,_>(p,st,input,signal,timed::Action::Extra(cmd)));
    }
    entry::Result::Returned(n)
}
}
