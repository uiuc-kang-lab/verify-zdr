//! Two causally ordered activations of the original joint application experiment.
use crate::joint as game;
use vstd::prelude::*;
verus! {

pub struct Address { pub context:usize, pub attempt:usize, pub socket:usize }
pub enum Action { Prepare(Address), Submit(Address), Wait }
pub enum Directive { Prepare(Address), Submit(Address,nat), Wait }
pub struct Parked { pub owner:Address, pub record:Seq<u8> }
pub struct Notice { pub owner:Address, pub record_bytes:nat }
pub enum Release<L> { Prepared(Notice), Submitted(Address,L), None }
pub struct Visible<P> {
    pub notice:Option<Notice>, // optional adversary-facing instrumentation; never a wire field
    pub application:Option<P>, // ordinary public outcome, only from the submission backend
}
pub struct Protected<R> {pub app:R, pub used:Set<Address>, pub parked:Map<Address,Parked>, pub awaiting_receipt:Map<Address,Parked>}
pub type Saved=Map<Address,nat>;
pub type State<R>=(Protected<R>,Saved);

/// The original functionality supplies an actual private outcome and its owner.
/// Request data and the ordinary submit backend stay within the functionality.
pub type Prepare<R,U,K>=spec_fn(R,U,Address,K)->(R,Option<Parked>);
pub type Submit<R,U,K,L>=spec_fn(R,U,Address,nat,K)->(R,L,bool);
pub type Publish<L,T,P>=spec_fn(Address,nat,L,T)->P;
pub type Share<T>=spec_fn(Notice,T)->bool;

pub open spec fn fresh<R>(app:R)->State<R> {
    (Protected{app,used:Set::empty(),parked:Map::empty(),awaiting_receipt:Map::empty()},Map::empty())
}
pub open spec fn coherent<R>(s:State<R>)->bool {
    &&& s.1.dom()==s.0.parked.dom()
    &&& s.0.parked.dom().subset_of(s.0.used)
    &&& s.0.awaiting_receipt.dom().subset_of(s.0.used)
    &&& s.0.awaiting_receipt.dom().disjoint(s.0.parked.dom())
    &&& forall|a:Address| s.0.awaiting_receipt.contains_key(a) ==> (#[trigger] s.0.awaiting_receipt[a]).owner==a
    &&& forall|a:Address| s.0.parked.contains_key(a) ==> ({
        let p=#[trigger] s.0.parked[a];
        &&& p.owner==a && s.1[a]==p.record.len()
    })
}
pub open spec fn proposal<T>(m:Saved,a:Action,_t:T)->Directive {
    match a {
        Action::Prepare(k)=>Directive::Prepare(k),
        Action::Submit(k) if m.contains_key(k)=>Directive::Submit(k,m[k]),
        _=>Directive::Wait,
    }
}

pub open spec fn functionality<R,U,K,L>(prepare:Prepare<R,U,K>,submit:Submit<R,U,K,L>,
    f:Protected<R>,u:U,a:Action,d:Directive,k:K)->(Protected<R>,Release<L>,Seq<game::PrivateReply>) {
    match (a,d) {
        (Action::Prepare(key),Directive::Prepare(target)) if key==target && !f.used.contains(key)=>{
            let (app,returned)=prepare(f.app,u,key,k);
            match returned {
                Some(p) if p.owner==key=>(
                    Protected{app,used:f.used.insert(key),parked:f.parked.insert(key,p),awaiting_receipt:f.awaiting_receipt},
                    Release::Prepared(Notice{owner:key,record_bytes:p.record.len()}),Seq::empty()),
                _=>(Protected{app,..f},Release::None,Seq::empty()),
            }
        },
        (Action::Submit(key),Directive::Submit(target,n)) if key==target && f.parked.contains_key(key)
            && f.parked[key].owner==key && f.parked[key].record.len()==n=>{
            let (app,release,published)=submit(f.app,u,key,n,k);
            (Protected{app,used:f.used,parked:f.parked.remove(key),
                awaiting_receipt:if published {f.awaiting_receipt.insert(key,f.parked[key])}else{f.awaiting_receipt}},Release::Submitted(key,release),Seq::empty())
        },
        _=>(f,Release::None,Seq::empty()),
    }
}
pub open spec fn publish<L,T,P>(share:Share<T>,show:Publish<L,T,P>,
    m:Saved,a:Action,d:Directive,r:Release<L>,t:T)->(Saved,Visible<P>) {
    match (a,d,r) {
        (Action::Prepare(key),Directive::Prepare(target),Release::Prepared(n)) if key==target && n.owner==key=>
            (m.insert(key,n.record_bytes),Visible{notice:if share(n,t){Some(n)}else{None},application:None}),
        (Action::Submit(key),Directive::Submit(target,n),Release::Submitted(s,l)) if key==target && key==s=>
            (m.remove(key),Visible{notice:None,application:Some(show(key,n,l,t))}),
        _=>(m,Visible{notice:None,application:None}),
    }
}
pub open spec fn world<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,
    share:Share<T>,show:Publish<L,T,P>)->game::World<State<R>,(K,T),Visible<P>,U,Action> {
    game::ideal(
        |m:Saved,a:Action,t:T|proposal(m,a,t),
        |f:Protected<R>,u:U,a:Action,d:Directive,k:K|functionality(prep,send,f,u,a,d,k),
        |m:Saved,a:Action,d:Directive,r:Release<L>,t:T|publish(share,show,m,a,d,r,t))
}

/// Positive disclosure has no application output or private delivery. It is
/// visible to the simulator immediately after prepare, even if the run stops here.
pub proof fn prepared<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,share:Share<T>,show:Publish<L,T,P>,
    s:State<R>,u:U,key:Address,k:K,t:T,p:Parked)
    requires !s.0.used.contains(key), prep(s.0.app,u,key,k).1==Some(p),p.owner==key,
    ensures ({
        let out=world(prep,send,share,show)(s,u,Action::Prepare(key),(k,t));
        let n=Notice{owner:key,record_bytes:p.record.len()};
        &&& proposal(s.1,Action::Prepare(key),t)==Directive::Prepare(key)
        &&& out.0.0.app==prep(s.0.app,u,key,k).0
        &&& out.0.0.parked==s.0.parked.insert(key,p) && out.0.0.used==s.0.used.insert(key)
        &&& out.0.1==s.1.insert(key,p.record.len())
        &&& out.1.application.is_none() && out.2.len()==0
        &&& out.1.notice==(if share(n,t){Some(n)}else{None})
    }),
{}

/// The later proposal already contains the saved length before that activation's
/// backend runs. Submission queues the true record privately for its addressed receipt.
pub proof fn submitted<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,share:Share<T>,show:Publish<L,T,P>,
    s:State<R>,u:U,key:Address,k:K,t:T)
    requires coherent(s),s.0.parked.contains_key(key),
    ensures ({
        let p=s.0.parked[key];let n=p.record.len();
        let out=world(prep,send,share,show)(s,u,Action::Submit(key),(k,t));
        let (app,l,published)=send(s.0.app,u,key,n,k);
        &&& proposal(s.1,Action::Submit(key),t)==Directive::Submit(key,n)
        &&& out.0.0.app==app && out.0.0.parked==s.0.parked.remove(key)
        &&& out.0.0.used==s.0.used && out.0.1==s.1.remove(key)
        &&& out.1.application==Some(show(key,n,l,t)) && out.2.len()==0
        &&& out.0.0.awaiting_receipt==(if published {s.0.awaiting_receipt.insert(key,p)}else{s.0.awaiting_receipt})
        &&& world(prep,send,share,show)(out.0,u,Action::Submit(key),(k,t)).0==out.0
        &&& world(prep,send,share,show)(out.0,u,Action::Prepare(key),(k,t)).0==out.0
    }),
{ assert(s.0.parked[key].owner==key); }

pub proof fn maintain<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,share:Share<T>,show:Publish<L,T,P>,
    s:State<R>,u:U,a:Action,k:K,t:T)
    requires coherent(s),
    ensures coherent(world(prep,send,share,show)(s,u,a,(k,t)).0),
{
    match a {
        Action::Prepare(key)=>{
            if !s.0.used.contains(key) {
                if let Some(p)=prep(s.0.app,u,key,k).1 {
                    if p.owner==key {prepared(prep,send,share,show,s,u,key,k,t,p);}
                }
            }
        },
        Action::Submit(key)=>{
            if s.0.parked.contains_key(key) {submitted(prep,send,share,show,s,u,key,k,t);}
        },
        Action::Wait=>{},
    }
}

/// A misaddressed or incorrectly sized proposal cannot consume a held record.
pub proof fn wrong_directive<R,U,K,L>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,f:Protected<R>,u:U,
    key:Address,target:Address,n:nat,k:K)
    requires key!=target || !f.parked.contains_key(key) || f.parked[key].owner!=key || f.parked[key].record.len()!=n,
    ensures functionality(prep,send,f,u,Action::Submit(key),Directive::Submit(target,n),k)==(f,Release::None,Seq::empty()),
{}

pub proof fn stopped_after_prepare<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,
    share:Share<T>,show:Publish<L,T,P>,env:game::Env<Visible<P>,U>,host:game::Host<Visible<P>,Action>,
    s:State<R>,h:game::History<Visible<P>>,cmd:(U,game::Bytes),tape:Seq<(K,T)>,key:Address,p:Parked)
    requires tape.len()>0,env(h)==Some(cmd),host(game::host_history(h),cmd.1)==Action::Prepare(key),
        !s.0.used.contains(key),prep(s.0.app,cmd.0,key,tape[0].0).1==Some(p),p.owner==key,
        ({let w=world(prep,send,share,show);let r=game::advance(w,host,s,h,cmd,tape[0]).1;
            tape.len()==1 || env(h.push(r)).is_none()}),
    ensures ({
        let w=world(prep,send,share,show);let row=game::advance(w,host,s,h,cmd,tape[0]).1;
        &&& game::run(w,env,host,s,h,tape)==h.push(row) && row.signal==cmd.1
        &&& row.public.application.is_none() && row.private.len()==0
        &&& row.public.notice==(if share(Notice{owner:key,record_bytes:p.record.len()},tape[0].1)
            {Some(Notice{owner:key,record_bytes:p.record.len()})}else{None})
    }),
{
    let w=world(prep,send,share,show);
    prepared(prep,send,share,show,s,cmd.0,key,tape[0].0,tape[0].1,p);
    reveal_with_fuel(game::run,2);
}

/// Two actual issued commands with their host signals. The environment chooses the
/// second command from the first returned history and can stop instead.
pub proof fn two_activations<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,
    share:Share<T>,show:Publish<L,T,P>,env:game::Env<Visible<P>,U>,host:game::Host<Visible<P>,Action>,
    s:State<R>,h:game::History<Visible<P>>,cmd:(U,game::Bytes),next:(U,game::Bytes),one:(K,T),two:(K,T),
    key:Address,p:Parked)
    requires coherent(s),env(h)==Some(cmd),host(game::host_history(h),cmd.1)==Action::Prepare(key),
        !s.0.used.contains(key),prep(s.0.app,cmd.0,key,one.0).1==Some(p),p.owner==key,
        ({let w=world(prep,send,share,show);let first=game::advance(w,host,s,h,cmd,one);
            let past=h.push(first.1);env(past)==Some(next) && host(game::host_history(past),next.1)==Action::Submit(key)}),
    ensures ({
        let w=world(prep,send,share,show);
        let first=game::advance(w,host,s,h,cmd,one);let past=h.push(first.1);
        let second=game::advance(w,host,first.0,past,next,two);
        let ordinary=send(first.0.0.app,next.0,key,p.record.len(),two.0);
        &&& game::run(w,env,host,s,h,seq![one,two])==past.push(second.1)
        &&& first.1.signal==cmd.1 && first.1.public.application.is_none() && first.1.private.len()==0
        &&& second.1.signal==next.1 && second.1.public.application==Some(show(key,p.record.len(),ordinary.1,two.1))
        &&& second.0.0.awaiting_receipt==(if ordinary.2 {first.0.0.awaiting_receipt.insert(key,p)}else{first.0.0.awaiting_receipt})
        &&& second.1.private.len()==0 && !second.0.0.parked.contains_key(key) && !second.0.1.contains_key(key)
    }),
{
    let w=world(prep,send,share,show);
    let first=game::advance(w,host,s,h,cmd,one);
    prepared(prep,send,share,show,s,cmd.0,key,one.0,one.1,p);
    maintain(prep,send,share,show,s,cmd.0,Action::Prepare(key),one.0,one.1);
    submitted(prep,send,share,show,first.0,next.0,key,two.0,two.1);
    reveal_with_fuel(game::run,3);
    let tape=seq![one,two];
    assert(tape.skip(1) =~= seq![two]);
    assert(tape.skip(1).skip(1) =~= Seq::<(K,T)>::empty());
}

/// The two private outcomes can have unrelated contents. Equal addressed lengths
/// give exactly the same simulator successor and adversary-facing prepare observation.
pub proof fn prepare_privacy<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,
    share:Share<T>,show:Publish<L,T,P>,s:State<R>,r:State<R>,u:U,v:U,key:Address,k:K,j:K,t:T,p:Parked,q:Parked)
    requires s.1==r.1,!s.0.used.contains(key),!r.0.used.contains(key),
        prep(s.0.app,u,key,k).1==Some(p),prep(r.0.app,v,key,j).1==Some(q),
        p.owner==key,q.owner==key,p.record.len()==q.record.len(),
    ensures ({
        let w=world(prep,send,share,show);let a=w(s,u,Action::Prepare(key),(k,t));let b=w(r,v,Action::Prepare(key),(j,t));
        &&& a.0.1==b.0.1 && a.1==b.1 && a.2==b.2
    }),
{
    prepared(prep,send,share,show,s,u,key,k,t,p);
    prepared(prep,send,share,show,r,v,key,j,t,q);
}

pub proof fn empty_start<R>(r:R)
    ensures coherent(fresh(r)),
{}

pub proof fn unready<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,share:Share<T>,show:Publish<L,T,P>,
    s:State<R>,u:U,key:Address,k:K,t:T)
    requires s.0.used.contains(key) || (match prep(s.0.app,u,key,k).1 {None=>true,Some(p)=>p.owner!=key}),
    ensures ({
        let out=world(prep,send,share,show)(s,u,Action::Prepare(key),(k,t));
        &&& out.0.1==s.1 && out.0.0.parked==s.0.parked && out.0.0.awaiting_receipt==s.0.awaiting_receipt
        &&& out.1.notice.is_none() && out.1.application.is_none() && out.2.len()==0
    }),
{}

pub open spec fn names(a:Action,k:Address)->bool {
    match a { Action::Prepare(key)=>key==k, Action::Submit(key)=>key==k, Action::Wait=>false }
}

/// Unrelated addresses retain both submission authority and any queued true response.
pub proof fn other_owner<R,U,K,L,T,P>(prep:Prepare<R,U,K>,send:Submit<R,U,K,L>,share:Share<T>,show:Publish<L,T,P>,
    s:State<R>,u:U,a:Action,other:Address,k:K,t:T)
    requires !names(a,other),
    ensures ({
        let out=world(prep,send,share,show)(s,u,a,(k,t)).0;
        &&& out.1.contains_key(other)==s.1.contains_key(other)
        &&& s.1.contains_key(other) ==> out.1[other]==s.1[other]
        &&& out.0.parked.contains_key(other)==s.0.parked.contains_key(other)
        &&& s.0.parked.contains_key(other) ==> out.0.parked[other]==s.0.parked[other]
        &&& out.0.awaiting_receipt.contains_key(other)==s.0.awaiting_receipt.contains_key(other)
        &&& s.0.awaiting_receipt.contains_key(other) ==> out.0.awaiting_receipt[other]==s.0.awaiting_receipt[other]
    }),
{ match a {Action::Prepare(_)=>{},Action::Submit(_)=>{},Action::Wait=>{}} }
}
