//! A host carries its own memory between actual returned response calls.
//! Control and sizing draw from separate finite tables. The exterior arms
//! retain separate host memory, complete sessions and marked environment views.
use crate::{adaptive_law as law,class_law,marked_response as marked,paired_law,response_law as app,
    round_law::Row,tape_law as tape,weighted};
use marked::{History,Issue,Marked,Opening,Public};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use owned_application::Checkpoint as RealCheckpoint;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

verus! {

pub type Action = (usize,bool);
pub type State<A,M,E,U> = (A,M,Option<Opening<E,U>>);
pub type Source<H,S,E,U,M> = spec_fn(M,History<E,U>)->app::Source<H,S>;
pub type Target<K,T,E,U,M> = spec_fn(M,History<E,U>)->app::Target<K,T>;
pub type L<H,S,M,E,U> = State<app::Position<S,app::Left<H>>,M,E,U>;
pub type R<K,T,M,E,U> = State<app::Position<T,app::Right<K>>,M,E,U>;

#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(M)]
pub ghost struct Strategy<E,U,M> {
    pub environment_coins:Seq<E>,
    pub control_words:Seq<u16>,
    pub sizing_words:Seq<u16>,
    pub resources:nat,
    pub issue:spec_fn(History<E,U>,E)->Issue<U>,
    pub select:spec_fn(M,Seq<Public>,Seq<u8>,u16)->(Action,M),
    pub returned:spec_fn(M,Action,u16,app::Wire)->M,
}

impl<E,U,M> Strategy<E,U,M> {
    pub open spec fn valid(self)->bool {
        self.environment_coins.len()>0 && self.control_words.len()>0 && self.sizing_words.len()>0 && self.resources>0
    }
    pub open spec fn width(self)->nat {
        ((self.resources*self.environment_coins.len())*self.control_words.len())*self.sizing_words.len()
    }
    pub open spec fn coin(self,i:nat)->E {
        self.environment_coins[(((i/self.sizing_words.len())/self.control_words.len())%self.environment_coins.len()) as int]
    }
    pub open spec fn control(self,i:nat)->u16 {
        self.control_words[((i/self.sizing_words.len())%self.control_words.len()) as int]
    }
    pub open spec fn size(self,i:nat)->u16 {self.sizing_words[(i%self.sizing_words.len()) as int]}
    pub open spec fn opening(self,h:History<E,U>,i:nat)->Opening<E,U> {
        (self.coin(i),(self.issue)(h,self.coin(i)))
    }
    pub open spec fn selected(self,m:M,h:History<E,U>,i:nat)->(Action,M) {
        (self.select)(m,marked::public(h),self.opening(h,i).1.signal,self.control(i))
    }
    pub open spec fn controls(self,m:M,h:History<E,U>)->app::Schedule {
        app::Schedule {
            send:|_:Seq<app::Wire>,i:nat| {
                let (s,on)=self.selected(m,h,i).0;
                (s,on,self.size(i))
            },
            poll:|_:Seq<Row>,i:nat|self.opening(h,i).1.poll,
        }
    }
    pub open spec fn slot(self,k:nat,e:nat,c:nat,w:nat)->nat {
        ((k*self.environment_coins.len()+e)*self.control_words.len()+c)*self.sizing_words.len()+w
    }
}

/// Every ordered combination has an index in each resource replica. Equal
/// values at different positions retain all their tickets.
pub proof fn axes<E,U,M>(p:Strategy<E,U,M>,k:nat,e:nat,c:nat,w:nat)
    requires p.valid(),k<p.resources,e<p.environment_coins.len(),c<p.control_words.len(),w<p.sizing_words.len(),
    ensures ({
        let i=p.slot(k,e,c,w);
        &&& i<p.width() && p.coin(i)==p.environment_coins[e as int]
        &&& p.control(i)==p.control_words[c as int] && p.size(i)==p.sizing_words[w as int]
    }),
{
    let a=p.environment_coins.len();let b=p.control_words.len();let z=p.sizing_words.len();
    let q=k*a+e;let r=q*b+c;let i=r*z+w;
    assert(q<p.resources*a) by(nonlinear_arith) requires k<p.resources,e<a,q==k*a+e,a>0;
    assert(r<(p.resources*a)*b) by(nonlinear_arith) requires q<p.resources*a,r==q*b+c,c<b,b>0;
    assert(i<((p.resources*a)*b)*z) by(nonlinear_arith) requires r<(p.resources*a)*b,i==r*z+w,w<z,z>0;
    lemma_fundamental_div_mod_converse(i as int,z as int,r as int,w as int);
    lemma_fundamental_div_mod_converse(r as int,b as int,q as int,c as int);
    lemma_fundamental_div_mod_converse(q as int,a as int,k as int,e as int);
}

/// The socket, enabling flag, and strategy memory at selection cannot change
/// with the current sizing draw. The current private poll is also fixed.
pub proof fn before_size<E,U,M>(p:Strategy<E,U,M>,m:M,h:History<E,U>,k:nat,e:nat,c:nat,a:nat,b:nat)
    requires p.valid(),k<p.resources,e<p.environment_coins.len(),c<p.control_words.len(),
        a<p.sizing_words.len(),b<p.sizing_words.len(),
    ensures ({
        let i=p.slot(k,e,c,a);let j=p.slot(k,e,c,b);
        &&& p.opening(h,i)==p.opening(h,j) && p.selected(m,h,i)==p.selected(m,h,j)
        &&& p.size(i)==p.sizing_words[a as int] && p.size(j)==p.sizing_words[b as int]
    }),
{
    axes(p,k,e,c,a);axes(p,k,e,c,b);
}

/// Before publication, count the installed policy's actual selected ranks for
/// one fixed environment draw, host control draw and resource block.
pub open spec fn rank_count<E,U,M>(p:Strategy<E,U,M>,policy:&weighted::Policy,k:nat,e:nat,c:nat,
    rank:usize,end:nat)->nat
    decreases end,
{
    if end==0 {0} else {
        let w=(end-1) as nat;
        rank_count(p,policy,k,e,c,rank,w)+if policy.chosen(p.size(p.slot(k,e,c,w)))==rank {1nat}else{0nat}
    }
}

proof fn tally_words<E,U,M>(p:Strategy<E,U,M>,policy:&weighted::Policy,k:nat,e:nat,c:nat,rank:usize,end:nat)
    requires p.valid(),k<p.resources,e<p.environment_coins.len(),c<p.control_words.len(),
        p.sizing_words==Seq::new(65536,|j:int|j as u16),
        weighted::eligible(policy.support(),policy.cap(),policy.tickets()),end<=65536,
    ensures rank_count(p,policy,k,e,c,rank,end)==weighted::draws(policy.tickets(),rank,end),
    decreases end,
{
    if end>0 {
        let w=(end-1) as nat;
        tally_words(p,policy,k,e,c,rank,w);
        axes(p,k,e,c,w);
        assert(p.size(p.slot(k,e,c,w))==w as u16);
    }
}

/// With all u16 sizing words equally represented, each preselected control
/// branch has the exact public-table rank counts. The actual returned header
/// and any censoring still come from that arm's separate conditional tickets.
pub proof fn uniform_rank<E,U,M>(p:Strategy<E,U,M>,policy:&weighted::Policy,k:nat,e:nat,c:nat,rank:usize)
    requires p.valid(),k<p.resources,e<p.environment_coins.len(),c<p.control_words.len(),
        p.sizing_words==Seq::new(65536,|j:int|j as u16),
        weighted::eligible(policy.support(),policy.cap(),policy.tickets()),
    ensures ({
        let table=policy.tickets();let n=table.len();
        &&& rank_count(p,policy,k,e,c,rank,65536)==weighted::draws(table,rank,65536)
        &&& rank_count(p,policy,k,e,c,rank,65536)==
            (65536nat/n)*weighted::occurrences(table,rank,n)+weighted::occurrences(table,rank,65536nat%n)
    }),
{
    tally_words(p,policy,k,e,c,rank,65536);
    weighted::cycles(policy.tickets(),rank,65536);
}

pub proof fn host_inputs<E,U,M>(p:Strategy<E,U,M>,m:M,h:History<E,U>,g:History<E,U>,i:nat,j:nat)
    requires marked::public(h)==marked::public(g),p.opening(h,i).1.signal==p.opening(g,j).1.signal,
        p.control(i)==p.control(j),
    ensures p.selected(m,h,i)==p.selected(m,g,j),
{}

pub open spec fn lift<A,E,U,M>(local:law::Tickets<A,Row>,h:History<E,U>,p:Strategy<E,U,M>,s:State<A,M,E,U>)
    ->Seq<law::Ticket<State<A,M,E,U>,Marked<E,U>>> {
    local(s.0,marked::raw(h)).map(|i:int,t:law::Ticket<A,Row>| {
        let o=p.opening(h,i as nat);let (action,mid)=p.selected(s.1,h,i as nat);
        match t.1 {
            Some(row)=>((t.0,(p.returned)(mid,action,p.size(i as nat),row.0),None),Some((o,row))),
            None=>((t.0,mid,Some(o)),None),
        }
    })
}

pub open spec fn left<E,U,H:RealCheckpoint,S,M>(data:Source<H,S,E,U,M>,p:Strategy<E,U,M>)
    ->law::Tickets<L<H,S,M,E,U>,Marked<E,U>> {
    |s:L<H,S,M,E,U>,h:History<E,U>|lift(app::source_law(data(s.1,h)),h,p,s)
}
pub open spec fn right<E,U,K:Checkpoint,T,M>(data:Target<K,T,E,U,M>,p:Strategy<E,U,M>)
    ->law::Tickets<R<K,T,M,E,U>,Marked<E,U>> {
    |s:R<K,T,M,E,U>,h:History<E,U>|lift(app::target_law(data(s.1,h)),h,p,s)
}

pub open spec fn source_valid<C:Primitives,H:RealCheckpoint,S,E,U,M>(data:Source<H,S,E,U,M>,p:Strategy<E,U,M>)->bool {
    forall|m:M,h:History<E,U>|app::source_kernel::<C,H,S>(#[trigger] data(m,h),p.controls(m,h),p.width())
}
pub open spec fn target_valid<C:Primitives,K:Checkpoint,T,E,U,M>(data:Target<K,T,E,U,M>,policy:&weighted::Policy,p:Strategy<E,U,M>)->bool {
    forall|m:M,h:History<E,U>|app::target_kernel::<C,K,T>(#[trigger] data(m,h),policy,p.controls(m,h),p.width())
}

pub open spec fn step<A,E,U,M>(p:Strategy<E,U,M>,m:M,h:History<E,U>,i:int,
    actual:law::Ticket<A,Row>,next:law::Ticket<State<A,M,E,U>,Marked<E,U>>)->bool {
    let (action,mid)=p.selected(m,h,i as nat);let o=p.opening(h,i as nat);
    &&& actual.0==next.0.0
    &&& match actual.1 {
        Some(r)=>next.1==Some((o,r)) && next.0.1==(p.returned)(mid,action,p.size(i as nat),r.0) && next.0.2.is_none(),
        None=>next.1.is_none() && next.0.1==mid && next.0.2==Some(o),
    }
}

pub proof fn source_edge<C:Primitives,H:RealCheckpoint,S,E,U,M>(
    data:Source<H,S,E,U,M>,p:Strategy<E,U,M>,s:L<H,S,M,E,U>,h:History<E,U>,i:int,
)
    requires source_valid::<C,H,S,E,U,M>(data,p),0<=i<p.width(),
    ensures ({
        let ds=data(s.1,h);let q=marked::raw(h);let e=ds(s.0,q)[i];
        let v=app::source_law(ds)(s.0,q)[i];let n=left(data,p)(s,h)[i];
        &&& step(p,s.1,h,i,v,n) && v.1.is_none()==e.1.is_none()
        &&& e.1 matches Some(cert) ==> (cert.sound::<C>() && cert.start()==s.0 && cert.end()==n.0.0
            && cert.word()==p.size(i as nat) && (cert.cut().socket,cert.enabled())==p.selected(s.1,h,i as nat).0
            && cert.cut().poll==p.opening(h,i as nat).1.poll
            && app::source_history(n.0.0.1)==marked::raw(h.push(n.1.unwrap())))
    }),
{
    let ds=data(s.1,h);let q=marked::raw(h);
    app::source_edge::<C,H,S>(ds,p.controls(s.1,h),p.width(),s.0,q,i);
    let n=left(data,p)(s,h)[i];let e=ds(s.0,q)[i];
    if e.1.is_some() {let m=n.1.unwrap();assert(marked::raw(h.push(m)) =~= q.push(m.1));}
}

pub proof fn target_edge<C:Primitives,K:Checkpoint,T,E,U,M>(
    data:Target<K,T,E,U,M>,policy:&weighted::Policy,p:Strategy<E,U,M>,s:R<K,T,M,E,U>,h:History<E,U>,i:int,
)
    requires target_valid::<C,K,T,E,U,M>(data,policy,p),0<=i<p.width(),
    ensures ({
        let ds=data(s.1,h);let q=marked::raw(h);let e=ds(s.0,q)[i];
        let v=app::target_law(ds)(s.0,q)[i];let n=right(data,p)(s,h)[i];
        &&& step(p,s.1,h,i,v,n) && v.1.is_none()==e.1.is_none()
        &&& e.1 matches Some(cert) ==> (cert.sound::<C>(policy) && cert.start()==s.0 && cert.end()==n.0.0
            && cert.word()==p.size(i as nat) && (cert.record().decision().socket(),cert.record().result().is_some())==p.selected(s.1,h,i as nat).0
            && cert.record().cut().poll==p.opening(h,i as nat).1.poll
            && app::target_history(n.0.0.1)==marked::raw(h.push(n.1.unwrap())))
    }),
{
    let ds=data(s.1,h);let q=marked::raw(h);
    app::target_edge::<C,K,T>(ds,policy,p.controls(s.1,h),p.width(),s.0,q,i);
    let n=right(data,p)(s,h)[i];let e=ds(s.0,q)[i];
    if e.1.is_some() {let m=n.1.unwrap();assert(marked::raw(h.push(m)) =~= q.push(m.1));}
}

pub open spec fn remembers(q:Issue<()>)->Strategy<(),(),u16> {
    Strategy{environment_coins:seq![()],control_words:seq![0u16],sizing_words:seq![37u16,91u16],resources:1,
        issue:|_,_|q,select:|m:u16,_,_,_|((m as usize,true),m),returned:|_,_,word,_|word}
}

/// Equal first environment marks can lead to different second socket choices
/// through the host's private memory of its previous sizing word. This finite
/// strategy example takes a common return; it makes no reachability claim.
pub proof fn remember_prior_word(q:Issue<()>,r:Row)
    ensures ({
        let p=remembers(q);let h=Seq::<Marked<(),()>>::empty();
        let calls=|_:(),_:Seq<Row>|seq![((),Some(r)),((),Some(r))];
        let prev=lift(calls,h,p,((),0u16,None));
        let a=prev[0];let b=prev[1];
        &&& a.1==b.1 && a.1.is_some() && a.0.1==37 && b.0.1==91
        &&& p.selected(a.0.1,h.push(a.1.unwrap()),0).0==(37usize,true)
        &&& p.selected(b.0.1,h.push(b.1.unwrap()),0).0==(91usize,true)
    }),
{
    let p=remembers(q);
    axes(p,0,0,0,0);axes(p,0,0,0,1);
    assert(p.slot(0,0,0,0)==0 && p.slot(0,0,0,1)==1);
}

/// Even a separately supplied terminal ballot on censorship sees only its
/// environment's prior marked history and currently issued opening.
pub type Censored<E,U> = spec_fn(History<E,U>,Option<Opening<E,U>>)->bool;
pub open spec fn missing<A,M,E,U>(ballot:Censored<E,U>)->law::Missing<State<A,M,E,U>,Marked<E,U>> {
    |s:State<A,M,E,U>,h:History<E,U>|ballot(h,s.2)
}

proof fn widths<C:Primitives,H:RealCheckpoint,K:Checkpoint,S,T,E,U,M>(
    source:Source<H,S,E,U,M>,target:Target<K,T,E,U,M>,policy:&weighted::Policy,p:Strategy<E,U,M>,
)
    requires p.valid(),source_valid::<C,H,S,E,U,M>(source,p),target_valid::<C,K,T,E,U,M>(target,policy,p),
    ensures p.width()>0,
        forall|s:L<H,S,M,E,U>,h:History<E,U>| #[trigger] left(source,p)(s,h).len()==p.width(),
        forall|s:R<K,T,M,E,U>,h:History<E,U>| #[trigger] right(target,p)(s,h).len()==p.width(),
{
    axes(p,0,0,0,0);
    assert forall|s:L<H,S,M,E,U>,h:History<E,U>| #[trigger] left(source,p)(s,h).len()==p.width() by {
        let ds=source(s.1,h);assert(ds(s.0,marked::raw(h)).len()==p.width());
    }
    assert forall|s:R<K,T,M,E,U>,h:History<E,U>| #[trigger] right(target,p)(s,h).len()==p.width() by {
        let ds=target(s.1,h);assert(ds(s.0,marked::raw(h)).len()==p.width());
    }
}

/// The two separate tallies start with the declared host memory, then each
/// arm carries its own control and return updates. Only marked environment
/// observations enter the stop/test. Accuracy of the actual conditional
/// ticket populations and reachability of nonempty initial prefixes are premises.
pub proof fn compare<C:Primitives,H:RealCheckpoint,K:Checkpoint,S,T,E,U,M>(
    source:Source<H,S,E,U,M>,target:Target<K,T,E,U,M>,policy:&weighted::Policy,p:Strategy<E,U,M>,
    a:app::Position<S,app::Left<H>>,b:app::Position<T,app::Right<K>>,start:M,h:History<E,U>,d:nat,
    stop:law::Test<Marked<E,U>>,test:law::Test<Marked<E,U>>,lm:Censored<E,U>,rm:Censored<E,U>,
)
    requires p.valid(),source_valid::<C,H,S,E,U,M>(source,p),target_valid::<C,K,T,E,U,M>(target,policy,p),
        app::source_history(a.1)==marked::raw(h),app::target_history(b.1)==marked::raw(h),
    ensures ({
        let l=left(source,p);let r=right(target,p);let n=p.width();
        let x=marked::accepts(l,(a,start,None),h,stop,test,missing(lm),n,d);
        let y=marked::accepts(r,(b,start,None),h,stop,test,missing(rm),n,d);
        let z=law::charge(paired_law::couple(l,r),(a,start,None),(b,start,None),stop,h,n,d);
        &&& x<=y+z && y<=x+z && z<=law::volume(n,d)
    }),
{
    widths::<C,H,K,S,T,E,U,M>(source,target,policy,p);
    tape::separate_tapes(left(source,p),right(target,p),(a,start,None),(b,start,None),h,stop,test,missing(lm),missing(rm),p.width(),d);
}

/// A sufficient condition for exact stopped-test equality is agreement of
/// joint marked rows and successor classes, including each censored ballot.
pub proof fn identical<C:Primitives,H:RealCheckpoint,K:Checkpoint,S,T,E,U,M,B>(
    source:Source<H,S,E,U,M>,target:Target<K,T,E,U,M>,policy:&weighted::Policy,p:Strategy<E,U,M>,
    a:app::Position<S,app::Left<H>>,b:app::Position<T,app::Right<K>>,start:M,h:History<E,U>,d:nat,
    lc:spec_fn(L<H,S,M,E,U>)->B,rc:spec_fn(R<K,T,M,E,U>)->B,
    stop:law::Test<Marked<E,U>>,test:law::Test<Marked<E,U>>,lm:Censored<E,U>,rm:Censored<E,U>,
)
    requires p.valid(),source_valid::<C,H,S,E,U,M>(source,p),target_valid::<C,K,T,E,U,M>(target,policy,p),
        app::source_history(a.1)==marked::raw(h),app::target_history(b.1)==marked::raw(h),lc((a,start,None))==rc((b,start,None)),
        forall|x:L<H,S,M,E,U>,y:R<K,T,M,E,U>,t:History<E,U>|lc(x)==rc(y) && !stop(t) ==>
            #[trigger] class_law::aligned(left(source,p),right(target,p),x,y,t,lc,rc,missing(lm),missing(rm)),
    ensures marked::accepts(left(source,p),(a,start,None),h,stop,test,missing(lm),p.width(),d)
        ==marked::accepts(right(target,p),(b,start,None),h,stop,test,missing(rm),p.width(),d),
{
    widths::<C,H,K,S,T,E,U,M>(source,target,policy,p);
    let l=left(source,p);let r=right(target,p);let x=(a,start,None);let y=(b,start,None);
    class_law::identical(l,r,x,y,h,lc,rc,stop,test,missing(lm),missing(rm),p.width(),d);
    tape::independent(l,x,h,stop,test,missing(lm),p.width(),d);
    tape::independent(r,y,h,stop,test,missing(rm),p.width(),d);
}

}
