//! Ordering the public response-boundary probe and a returned client receipt activation.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::{self,Address},application as a,delivery,ideal,joint as g,joint_view as j,public_frames as f,
    reader,routing as r,schedule as s,service,workers as w};
verus! {
pub open spec fn probe(i:nat)->r::Read {r::Read{address:i,budget:1}}
pub open spec fn exact(st:s::State,i:nat)->bool {
    i<st.c.len() && st.c[i as int].phase==4 && st.c[i as int].offset==61474 &&
        reader::known(ideal::project(st),probe(i))==Some(r::Answer::Bytes(seq![],true))
}
pub open spec fn finish_cursor(st:s::State,i:nat)->s::State {
    s::State{c:st.c.update(i as int,r::Cursor{phase:5,offset:0}),..st}
}
pub open spec fn data(st:s::State)->(Seq<r::Cursor>,delivery::State,Seq<s::Frames>,Map<crate::queue_game::Address,(j::Policy,crate::duplex::Frame,crate::duplex::Frame)>) {
    (st.c,st.queue,st.seen,st.pending)
}
pub proof fn eof<D:Hash>(v:w::Views,idx:Seq<Address>,st:s::State,i:nat,b:g::Bytes,q:r::Read)
    requires f::faithful(v,st),reader::well_formed(v),exact(st,i),q.address==i,q.budget>0,
    ensures s::advance::<D>(v,idx,st,b,s::Action::Read(q))==
        s::log(finish_cursor(st,i),b,s::Public::Read(q,r::Answer::Bytes(seq![],true)),seq![]),
{
    let m=ideal::project(st);assert(reader::known(m,q)==Some(r::Answer::Bytes(seq![],true)));
    reader::exact(v,st,q);let x=m.seen[i as int].1;assert(x.is_some());
    assert(j::bytes(x)+seq![] =~= x.unwrap());
    assert(s::record(st.seen,st.c[i as int],q,r::Answer::Bytes(seq![],true)) =~= st.seen);
}
pub open spec fn fresh(st:s::State,idx:Seq<Address>,a:Address)->bool {
    delivery::bound(idx,s::published(st),a) && !st.queue.1.contains_key(addressed::key(a))
}
pub open spec fn hazard(l:a::State,act:s::Action)->bool {
    match act {s::Action::Receive(addr,_,_)=>exact(l.2,addr.socket as nat) && fresh(l.2,l.1,addr),_=>false}
}
// Same public probe and signal schedule. Only the local fixed-width receipt gate is eager.
pub open spec fn early<D:Hash>(l:a::State,b:g::Bytes,act:s::Action)->s::State {
    match act {
        s::Action::Receive(addr,_,_) if exact(l.2,addr.socket as nat)=>{
            let t=s::advance::<D>(l.0,l.1,finish_cursor(l.2,addr.socket as nat),b,act);
            s::State{c:l.2.c,..t}
        },
        _=>s::advance::<D>(l.0,l.1,l.2,b,act),
    }
}
pub open spec fn world<D:Hash>()->g::World<a::State,(),s::Public,g::Bytes,s::Action> {
    |l:a::State,b:g::Bytes,act:s::Action,_:()|{let t=early::<D>(l,b,act);((l.0,l.1,t),t.h.last().public,t.h.last().private)}
}
pub open spec fn writer<D:Hash>(st:s::State,addr:Address,p:j::Policy,input:service::Input)->bool {
    let pol=s::through(p);let (q,r)=delivery::packets(s::published(st)[addr.socket as int],pol);
    service::observe::<D>(pol,input,q,r).1
}
pub proof fn receipt<D:Hash>(l:a::State,b:g::Bytes,addr:Address,p:j::Policy,input:service::Input)
    requires exact(l.2,addr.socket as nat),
    ensures ({
        let act=s::Action::Receive(addr,p,input);let st=l.2;let t=s::advance::<D>(l.0,l.1,st,b,act);
        let m=early::<D>(l,b,act);let k=addressed::key(addr);
        let returns=fresh(st,l.1,addr) && writer::<D>(st,addr,p,input) && st.queue.0.0.awaiting_receipt.contains_key(k);
        &&& t==s::log(st,b,s::Public::Delivery(delivery::Public::Refused(addr)),seq![])
        &&& m.h.last().private==if returns {seq![addressed::reply(addr,st.queue.0.0.awaiting_receipt[k].record)]}else{seq![]}
        &&& (m.h.last().public!=t.h.last().public)==fresh(st,l.1,addr)
        &&& (data(m)!=data(t))==fresh(st,l.1,addr)
        &&& !fresh(st,l.1,addr) ==> t==m
        &&& m.c==st.c && m.seen==st.seen
    }),
{
    let st=l.2;let end=finish_cursor(st,addr.socket as nat);let act=s::Action::Receive(addr,p,input);
    ideal::receipt::<D>(l.0,l.1,end,b,ideal::Command::Receive(addr,p,input));
    if fresh(st,l.1,addr) {
        delivery::delivery::<D>(s::published(st),l.1,st.queue,addr,s::through(p),input);
        let m=early::<D>(l,b,act);let k=addressed::key(addr);
        assert(m.queue.1.contains_key(k));assert(st.queue.1!=m.queue.1);
    }
}
pub proof fn rounds<D:Hash>(l:a::State,b:g::Bytes,act:s::Action)
    ensures ({
        let x=a::world::<D>()(l,b,act,());let y=world::<D>()(l,b,act,());
        &&& (x.1!=y.1)==hazard(l,act) && (!hazard(l,act) ==> x==y)
    }),
{
    if let s::Action::Receive(addr,p,input)=act {if exact(l.2,addr.socket as nat){receipt::<D>(l,b,addr,p,input);}}
}
// Compare the actions by identity, while retaining the distinct order of their public rows.
pub proof fn swap<D:Hash>(l:a::State,q:r::Read,rb:g::Bytes,cb:g::Bytes,addr:Address,p:j::Policy,input:service::Input)
    requires f::faithful(l.0,l.2),reader::well_formed(l.0),exact(l.2,q.address),q.budget>0,
    ensures ({
        let read=s::Action::Read(q);let receive=s::Action::Receive(addr,p,input);let st=l.2;
        let first=s::advance::<D>(l.0,l.1,st,rb,read);let after=s::advance::<D>(l.0,l.1,first,cb,receive);
        let client=s::advance::<D>(l.0,l.1,st,cb,receive);let last=s::advance::<D>(l.0,l.1,client,rb,read);
        let differs=q.address==addr.socket && fresh(st,l.1,addr);
        let released=differs && writer::<D>(st,addr,p,input) && st.queue.0.0.awaiting_receipt.contains_key(addressed::key(addr));
        &&& first.h.last()==last.h.last()
        &&& (after.h.last().public!=client.h.last().public)==differs
        &&& (after.h.last().private!=client.h.last().private)==released
        &&& (data(after)!=data(last))==differs
        &&& after.h!=last.h
    }),
{
    let st=l.2;let read=s::Action::Read(q);let receive=s::Action::Receive(addr,p,input);
    let first=s::advance::<D>(l.0,l.1,st,rb,read);let client=s::advance::<D>(l.0,l.1,st,cb,receive);
    eof::<D>(l.0,l.1,st,q.address,rb,q);
    f::preserved::<D>(l.0,l.1,st,cb,receive);
    eof::<D>(l.0,l.1,client,q.address,rb,q);
    let after=s::advance::<D>(l.0,l.1,first,cb,receive);let last=s::advance::<D>(l.0,l.1,client,rb,read);
    let i=st.h.len() as int;
    assert(first.h.last()==last.h.last());
    assert(after.h[i].public is Read && last.h[i].public is Delivery);
    assert(after.h!=last.h);
    assert(after.c==last.c && after.seen==last.seen);
    if q.address==addr.socket {
        receipt::<D>(l,cb,addr,p,input);let early=early::<D>(l,cb,receive);
        assert(after.queue==early.queue && after.pending==early.pending && after.h.last()==early.h.last());
        let give=fresh(st,l.1,addr) && writer::<D>(st,addr,p,input) && st.queue.0.0.awaiting_receipt.contains_key(addressed::key(addr));
        assert(client.h.last().private==seq![]);
        if give {assert(early.h.last().private.len()==1);} else {assert(early.h.last().private==seq![]);}
        assert((after.h.last().private!=client.h.last().private)==(fresh(st,l.1,addr) && writer::<D>(st,addr,p,input) && st.queue.0.0.awaiting_receipt.contains_key(addressed::key(addr))));
        assert((data(after)!=data(last))==fresh(st,l.1,addr));
    } else {
        assert(client.h.last()==after.h.last());
        assert(client.queue==after.queue && client.pending==after.pending);
    }
}
pub open spec fn first_early<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)->Option<nat> decreases t.len() {
    if t.len()==0 {None}else{match a::env(z,l.0.len())(l.2.h) {
        None=>None,Some((b,sig))=>{let act=(z.host)(g::host_history(l.2.h),sig);
            if hazard(l,act){Some(l.2.h.len())}else{first_early::<D>(a::world::<D>()(l,b,act,()).0,z,t.skip(1))}
        }
    }}
}
pub proof fn schedule<D:Hash>(l:a::State,z:s::Schedule,t:Seq<()>)
    requires a::launches(l.2.h)==l.2.c.len(),
    ensures ({
        let env=a::env(z,l.0.len());let h=l.2.h;let source=a::world::<D>();let eager=world::<D>();
        let hit=first_early::<D>(l,z,t);
        &&& g::first(eager,source,env,z.host,l,l,h,t,t)==if hit.is_some(){Some(g::Difference::Public)}else{None}
        &&& (g::run(eager,env,z.host,l,h,t)==g::run(source,env,z.host,l,h,t))==hit.is_none()
        &&& hit matches Some(pos) ==> h.len()<=pos<h.len()+t.len()
    }),decreases t.len(),
{
    let env=a::env(z,l.0.len());let h=l.2.h;let eager=world::<D>();let source=a::world::<D>();
    g::exact_first(eager,source,env,z.host,l,l,h,t,t);
    if t.len()>0 {if let Some((b,sig))=env(h) {
        let act=(z.host)(g::host_history(h),sig);rounds::<D>(l,b,act);
        if !hazard(l,act) {let n=source(l,b,act,()).0;
            match act {s::Action::NextLaunch=>{},s::Action::Read(_)=>{},s::Action::Receive(..)=>{},s::Action::Poll(_)=>{},s::Action::Confirm(..)=>{}}
            assert(b==sig);assert(n.2.h.drop_last() =~= h);
            schedule::<D>(n,z,t.skip(1));
        }
    }}
}
pub type Pair=g::Pair<a::State,a::State,(),(),s::Public,g::Bytes,s::Action>;
pub open spec fn paired(p:Pair,z:s::Schedule)->bool {
    p.left==p.right && p.left.2.h.len()==0 && p.left.2.c.len()==0 &&
        p.env==a::env(z,p.left.0.len()) && p.host==z.host && p.test==z.test
}
pub open spec fn hit<D:Hash>(p:Pair,z:s::Schedule)->bool {
    first_early::<D>(p.left,z,g::ltrial(p).tape).is_some()
}
pub proof fn weighted<D:Hash>(rows:a::Law<Pair>,z:s::Schedule)
    requires forall|i:int|0<=i<rows.len() ==> paired(#[trigger] rows[i].0,z),
    ensures ({
        let l=world::<D>();let r=a::world::<D>();let fee=g::shared_bit::passes(rows,|p:Pair|hit::<D>(p,z));
        let x=g::shared_bit::accepts(l,g::pushforward(rows,|p|g::ltrial(p)));
        let y=g::shared_bit::accepts(r,g::pushforward(rows,|p|g::rtrial(p)));
        &&& g::shared_bit::loss(l,r,rows)==fee
        &&& x<=y+fee && y<=x+fee
    }),decreases rows.len(),
{
    let l=world::<D>();let r=a::world::<D>();
    if rows.len()>0 {
        let p=rows.last().0;
        assert(paired(rows[rows.len()-1].0,z));
        assert(p.left.2.h =~= seq![]);
        assert(g::ltrial(p).tape =~= g::rtrial(p).tape);
        schedule::<D>(p.left,z,g::ltrial(p).tape);
        assert(g::cause(l,r,p).is_some()==hit::<D>(p,z));
        assert forall|i:int|0<=i<rows.drop_last().len() implies
            paired(#[trigger] rows.drop_last()[i].0,z) by {assert(rows.drop_last()[i]==rows[i]);}
        weighted::<D>(rows.drop_last(),z);
    }
    g::joint_bound(l,r,rows);
}
}
