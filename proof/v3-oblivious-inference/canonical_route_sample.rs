//! The canonical route's protected decoder feeds the owner's staged pipe.
//! Pair a single addressed sample using its public/OS-dependent shape and
//! two independently sized prefixes of the same private evaluator output.
use crate::{canonical_exchange_routes::{self as routes,Route}, canonical_slot_exchange as client,
    checked_slot_reads as reads, direct_preparation as prep, isolated_qwen as qwen,
    joint as j, staged_joint_view as v, staged_receipt_gate as gate,
    staged_source as stage, response_slot_handoff as slot};
use crate::{isolated_application as app,receipt_time_profile as receipt,staged_joint_kernel as kernel};
use confined_inference::{decoder::Decoder,native_float,qwen3,v3_prompt};
use date_boundary::{client::Established,effects::{Hash,Io},noise_nk::{Channel,Primitives}};
use crate::read_risk as risk;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub struct Pair<M,B,U> {
    pub real:v::State<M>, pub ideal:v::State<M>,
    pub left:v::Delivery<B>, pub right:v::Delivery<B>,
    pub owner:j::Address, pub request:v::Request<U>,
}

// The deployment identifies the registered decoder pipe. A stopped or failed
// stage can expose an empty queue. For a nonempty accepted prefix, the source
// must have reached EOF and the kernel cannot have accepted beyond that source.
pub open spec fn from_source<H>(body:Seq<u8>,ticks:Seq<reads::Tick<H>>,frozen:Option<Seq<u8>>)->bool {
    body.len()==0 || match stage::buffer(reads::run(ticks,frozen).history) {
        stage::Buffer::Ready(b)=>body.is_prefix_of(b), _=>false,
    }
}

pub open spec fn compatible<M,B,U>(p:Pair<M,B,U>,render:Seq<u8>)->bool {
    let s=p.real; let t=p.ideal;
    &&& s.pos<=s.body.len() && t.pos<=t.body.len()
    &&& match v::selected(p.owner,p.request) {None=>true, Some(q)=>{
        let a=gate::probe_shape(v::snapshot(s,p.left),s.pos,s.body.len(),q,p.left.result);
        let b=gate::probe_shape(v::snapshot(t,p.right),t.pos,t.body.len(),q,p.right.result);
        &&& a==b
        &&& gate::width(a)>0 ==> s.pos==t.pos && t.body.is_prefix_of(render)
    }}
}

pub open spec fn agreement<M,B,U>(p:Pair<M,B,U>)->bool {
    let q=v::selected(p.owner,p.request);
    &&& v::sampled_match(p.real,p.ideal,p.left,p.right,q)
    &&& v::sample(p.real,p.left,q)==v::sample(p.ideal,p.right,q)
}

pub proof fn common_sample<M,B,U>(p:Pair<M,B,U>,render:Seq<u8>)
    requires compatible(p,render),p.real.body.is_prefix_of(render)
    ensures agreement(p)
{
    let s=p.real; let t=p.ideal;
    let probe=v::selected(p.owner,p.request);
    if let Some(q)=probe {
        gate::sampled_width(v::snapshot(s,p.left),s.pos,s.body,q,p.left.result,());
        gate::sampled_width(v::snapshot(t,p.right),t.pos,t.body,q,p.right.result,());
        let n=gate::width(gate::probe_shape(v::snapshot(s,p.left),s.pos,s.body.len(),q,p.left.result));
        assert(s.body.subrange(s.pos as int,(s.pos+n) as int)
            =~= t.body.subrange(t.pos as int,(t.pos+n) as int));
    }
    v::sample_agrees(s,t,p.left,p.right,probe);
}

#[verifier::rlimit(60)]
pub fn execute<P:Primitives,S:Io,C:Io,D:Hash,F:FnMut()->bool,G:FnMut()->bool,H,E,M,B,U>(
    session:Established<Channel<P>>,server:&mut Channel<P>,peer:&mut S,client_io:&mut C,
    id:&[u8;8],template:&mut[u8;136],length:usize,owner_accepts:bool,
    original:&mut[u8],sending:&mut[u8],request_wire:&mut[u8],rx:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    decoder:&mut Decoder,logits:&mut[f32],cancelled:&mut F,tx:&mut[u8;30],sealed:&mut[u8;50],
    received:&mut[u8;50],opening:&mut[u8],output:&mut[u8],
    private_text:&str,private:&mut Decoder,private_logits:&mut[f32],private_cancel:G,
    Ghost(pre):Ghost<Seq<prep::Cut>>,Ghost(c):Ghost<slot::Cutoff>,Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,
    Ghost(request):Ghost<Route<E>>,Ghost(response):Ghost<Route<E>>,Ghost(receipt):Ghost<Route<E>>,
    Ghost(pair):Ghost<Pair<M,B,U>>)
    ->(out:client::Outcome)
    requires session.valid(),qwen::tables(),native_float::native_model(),
        old(decoder).valid(),old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        old(private).valid(),old(private).limit()>=v3_prompt::PREFILL_SLOTS+2,old(private_logits).len()==qwen3::VOCAB,
        forall|f:F|f.requires(()),forall|g:G|g.requires(()),
        forall|i:int|0<=i<pre.len() ==> !(#[trigger] pre[i] is Ticket),
    ensures out.network matches Some(Ok(done)) ==> (out.private matches Ok((record,stop)) ==> ({
        let r=done.exchange;
        let sent=final(request_wire)@;
        let req=done.request@;
        let delta=final(peer).observed().skip(old(peer).observed().len() as int);
        let user=if length<=64 {old(template)@.subrange(17,17+length as int)} else {Seq::empty()};
        let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
        let render=reads::body(Some(body));
        let caps=(old(rx)@.len(),old(scratch)@.len(),old(dest)@.len());
        let frozen=slot::direct(pre,record@,r.client,c).frozen;
        routes::count(request,sent,old(peer).received(),r.inbound@)==Some(sent.len()) &&
        client::request_join(session,*old(server),sent,req,caps,old(peer).received(),old(peer).received()+sent) &&
        routes::count(response,delta,old(client_io).received(),final(client_io).received())==Some(50) &&
        client::inverse(*old(server),req,body) && old(decoder).model_weights()==old(private).model_weights() &&
        user==private_text.spec_bytes() && r.evaluated.unwrap().1==stop && from_source(pair.real.body,ticks,frozen) ==>
            pair.real.body.is_prefix_of(render) && (compatible(pair,render) ==> agreement(pair))
    }))
{
    let ghost user=if length<=64 {template@.subrange(17,17+length as int)} else {Seq::empty()};
    let out=routes::execute::<P,S,C,D,F,G,H,E>(session,server,peer,client_io,id,template,length,owner_accepts,
        original,sending,request_wire,rx,scratch,dest,decoder,logits,cancelled,tx,sealed,received,opening,output,
        private_text,private,private_logits,private_cancel,Ghost(pre),Ghost(c),Ghost(ticks),
        Ghost(request),Ghost(response),Ghost(receipt));
    proof {
        let network=out.network; let private_result=out.private;
        if let Some(Ok(done))=network {
            if let Ok((record,stop))=private_result {
                let r=done.exchange;
                let frozen=slot::direct(pre,record@,r.client,c).frozen;
                let body=qwen::evaluator(old(decoder).model_weights())(user,r.evaluated.unwrap().1);
                let render=reads::body(Some(body));
                stage::frozen_source(ticks,frozen);
                let sent=request_wire@;
                let delta=peer.observed().skip(old(peer).observed().len() as int);
                let caps=(old(rx)@.len(),old(scratch)@.len(),old(dest)@.len());
                if routes::count(request,sent,old(peer).received(),r.inbound@)==Some(sent.len()) &&
                    client::request_join(session,*old(server),sent,done.request@,caps,
                        old(peer).received(),old(peer).received()+sent) &&
                    routes::count(response,delta,old(client_io).received(),client_io.received())==Some(50) &&
                    client::inverse(*old(server),done.request@,body) && old(decoder).model_weights()==old(private).model_weights() &&
                    user==private_text.spec_bytes() && r.evaluated.unwrap().1==stop && from_source(pair.real.body,ticks,frozen) {
                    let seen=reads::run(ticks,frozen).seen;
                    assert(seen.len()>0 ==> seen.is_prefix_of(render));
                    if pair.real.body.len()>0 {
                        assert(pair.real.body.is_prefix_of(seen));
                    }
                    {
                        assert(pair.real.body.is_prefix_of(render)) by {
                            assert forall|i:int|0<=i<pair.real.body.len() implies pair.real.body[i]==render[i] by {}
                        }
                        if compatible(pair,render) {common_sample(pair,render);}
                    }
                }
            }
        }
    }
    out
}
// Instantiate the addressed sample in a legal online ideal step. Ordinary
// host outputs and all other private replies remain separate obligations.
pub proof fn causal_round<R,M,F,A,O,T,K,C>(
    drive:receipt::Drive<M,A,T,O>,receiver:receipt::Receiver<R,A,O,K>,eval:app::Eval<K>,
    finish:app::Finish<K>,owner:j::Address,seed:spec_fn(F)->K,details:kernel::Details<F,A,O>,
    left:v::Driver<kernel::Machine<R,M,F>,Seq<u8>,A,C,receipt::View<O>>,
    render:v::Render,s:v::State<kernel::Machine<R,M,F>>,t:v::State<kernel::Machine<R,M,F>>,
    u:kernel::Req,a:A,x:C,y:T,reference:Seq<u8>)
    requires s.body.is_prefix_of(reference)
    ensures ({
        let right=kernel::causal(drive,receiver,eval,finish,owner,seed,details);
        let d=left(s.machine,u,a,x).1;
        let f=right(t.machine,u,a,y).1;
        let p=Pair{real:s,ideal:t,left:d,right:f,owner,request:u};
        let l=v::world(owner,left,render)(s,u,a,x);
        let r=v::world(owner,right,render)(t,u,a,y);
        let core=receipt::simulator(drive,receiver,eval,finish,owner)(
            (t.machine.0,t.machine.1),u.0,a,(seed(t.machine.2),y));
        &&& r.1==core.1
        &&& compatible(p,reference) ==> agreement(p) &&
            (d.before==f.before && d.after==f.after ==> l.2==r.2) &&
            (s.pos==t.pos ==> l.0.pos==r.0.pos)
        &&& (l.1==r.1)==(d.public==core.1)
    })
{
    let right=kernel::causal(drive,receiver,eval,finish,owner,seed,details);
    let p=Pair{real:s,ideal:t,left:left(s.machine,u,a,x).1,right:right(t.machine,u,a,y).1,owner,request:u};
    kernel::public_core(drive,receiver,eval,finish,owner,seed,details,t.machine,u,a,y);
    if compatible(p,reference) {common_sample(p,reference);}
}

// Both bodies persist across this staged epoch. Couple only the shape of each
// selected operation; its private bytes and the next cursor follow by induction.
pub open spec fn shape_trace<M,U,A,C,T,P>(owner:j::Address,
    left:v::Driver<M,U,A,C,P>,right:v::Driver<M,U,A,T,P>,render:v::Render,
    env:j::Env<P,v::Request<U>>,host:j::Host<P,A>,s:v::State<M>,t:v::State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<T>)->bool decreases lc.len() {
    if lc.len()==0 && rc.len()==0 {true}
    else {match env(h) {None=>true,Some(cmd)=>{
        if lc.len()==0 || rc.len()==0 {false} else {
            let a=host(j::host_history(h),cmd.1);
            let d=left(s.machine,cmd.0,a,lc[0]).1;
            let f=right(t.machine,cmd.0,a,rc[0]).1;
            let x=j::advance(v::world(owner,left,render),host,s,h,cmd,lc[0]);
            let y=j::advance(v::world(owner,right,render),host,t,h,cmd,rc[0]);
            &&& d.public==f.public && d.before==f.before && d.after==f.after
            &&& match v::selected(owner,cmd.0) {None=>true,Some(q)=>
                gate::probe_shape(v::snapshot(s,d),s.pos,s.body.len(),q,d.result)
                ==gate::probe_shape(v::snapshot(t,f),t.pos,t.body.len(),q,f.result)}
            &&& shape_trace(owner,left,right,render,env,host,x.0,y.0,h.push(x.1),lc.skip(1),rc.skip(1))
        }
    }}}
}

pub proof fn common_history<M,U,A,C,T,P>(owner:j::Address,
    left:v::Driver<M,U,A,C,P>,right:v::Driver<M,U,A,T,P>,render:v::Render,
    env:j::Env<P,v::Request<U>>,host:j::Host<P,A>,s:v::State<M>,t:v::State<M>,
    h:j::History<P>,lc:Seq<C>,rc:Seq<T>,reference:Seq<u8>)
    requires s.pos==t.pos,s.pos<=s.body.len(),t.pos<=t.body.len(),
        s.body.is_prefix_of(reference),t.body.is_prefix_of(reference),
        shape_trace(owner,left,right,render,env,host,s,t,h,lc,rc),
    ensures j::run(v::world(owner,left,render),env,host,s,h,lc)
        ==j::run(v::world(owner,right,render),env,host,t,h,rc),
    decreases lc.len(),
{
    if lc.len()>0 || rc.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(j::host_history(h),cmd.1);
            let d=left(s.machine,cmd.0,a,lc[0]).1;
            let f=right(t.machine,cmd.0,a,rc[0]).1;
            let p=Pair{real:s,ideal:t,left:d,right:f,owner,request:cmd.0};
            common_sample(p,reference);
            v::sample_agrees(s,t,d,f,v::selected(owner,cmd.0));
            let x=j::advance(v::world(owner,left,render),host,s,h,cmd,lc[0]);
            let y=j::advance(v::world(owner,right,render),host,t,h,cmd,rc[0]);
            assert(x.1==y.1);
            common_history(owner,left,right,render,env,host,x.0,y.0,h.push(x.1),lc.skip(1),rc.skip(1),reference);
        }
    }
}

// Each edge carries its own private answer witness. Only the matched mass of
// the original marginal laws is counted; the public driver never sees it.
pub proof fn shape_advantage<K,M,U,A,C,T,P>(owner:j::Address,
    left:v::Driver<M,U,A,C,P>,right:v::Driver<M,U,A,T,P>,render:v::Render,
    env:spec_fn(K)->j::Env<P,v::Request<U>>,host:j::Host<P,A>,test:spec_fn(K,j::History<P>)->bool,
    l:spec_fn(nat)->v::Draw<K,M,C>,r:spec_fn(nat)->v::Draw<K,M,T>,
    nl:nat,nr:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,w:spec_fn(nat)->real,
    li:spec_fn(nat)->nat,ri:spec_fn(nat)->nat,answer:spec_fn(nat)->Seq<u8>)
    requires risk::sum(nl,p)==1real,risk::sum(nr,q)==1real,
        forall|i:nat|i<nl ==> risk::projected_mass(m,w,li,i)<=#[trigger] p(i),
        forall|i:nat|i<nr ==> risk::projected_mass(m,w,ri,i)<=#[trigger] q(i),
        forall|k:nat|k<m ==> {
            let x=l(li(k));let y=r(ri(k));let s=x.start;let t=y.start;
            &&& #[trigger] w(k)>=0real && li(k)<nl && ri(k)<nr
            &&& w(k)>0real ==> x.case==y.case && s.pos==t.pos &&
                s.pos<=s.body.len() && t.pos<=t.body.len() &&
                s.body.is_prefix_of(answer(k)) && t.body.is_prefix_of(answer(k)) &&
                shape_trace(owner,left,right,render,env(x.case),host,s,t,seq![],x.coins,y.coins)
        },
    ensures ({
        let x=|i:nat|v::bit(owner,left,render,env,host,test,l(i));
        let y=|i:nat|v::bit(owner,right,render,env,host,test,r(i));
        let gap=risk::avg(nl,p,x)-risk::avg(nr,q,y);
        let bound=1real-risk::sum(m,w);
        -bound<=gap<=bound
    })
{
    let x=|i:nat|v::bit(owner,left,render,env,host,test,l(i));
    let y=|i:nat|v::bit(owner,right,render,env,host,test,r(i));
    let cost=|k:nat|if w(k)==0real {1real} else {0real};
    assert forall|k:nat|k<m implies 0real<=#[trigger] w(k) && li(k)<nl && ri(k)<nr &&
        -cost(k)<=x(li(k))-y(ri(k))<=cost(k) by {
        if w(k)>0real {
            let a=l(li(k));let b=r(ri(k));
            common_history(owner,left,right,render,env(a.case),host,a.start,b.start,
                seq![],a.coins,b.coins,answer(k));
        }
    }
    risk::transport_bound(nl,nr,m,p,q,w,li,ri,x,y,cost);
    let kept=|k:nat|1real-cost(k);
    let matched=|k:nat|w(k)*kept(k);
    assert forall|k:nat|k<m implies #[trigger] matched(k)==w(k) by {
        if w(k)==0real {} else {assert(cost(k)==0real);}
    }
    risk::finite_terms(m,matched,w);
    assert(risk::avg(m,w,kept)==risk::sum(m,matched));
}
}
