//! A stopped environment remembers what it issued as well as what it received.
//! Each arm runs on its own tapes and its own actual response tickets.
use crate::{adaptive_law as law,class_law,paired_law,response_law as app,round_law::Row,tape_law as tape,weighted};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use owned_application::Checkpoint as RealCheckpoint;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

verus! {

pub ghost struct Issue<U> {
    pub command:U,
    pub signal:Seq<u8>,
    pub poll:Option<usize>,
}

pub type Opening<E,U> = (E,Issue<U>);
pub type Marked<E,U> = (Opening<E,U>,Row);
pub type Public = (Seq<u8>,app::Wire);
pub type History<E,U> = Seq<Marked<E,U>>;

/// Hidden state also retains the current issue when its invocation is censored.
/// On a completed round the opening is already part of the full observation.
pub type State<A,E,U> = (A,Option<Opening<E,U>>);

#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(U)]
pub ghost struct Plan<E,U> {
    pub environment_coins:Seq<E>,
    pub host_words:Seq<u16>,
    pub resource_copies:nat,
    pub issue:spec_fn(History<E,U>,E)->Issue<U>,
    pub host:spec_fn(Seq<Public>,Seq<u8>,u16)->(usize,bool),
}

impl<E,U> Plan<E,U> {
    pub open spec fn valid(self)->bool {
        self.environment_coins.len()>0 && self.host_words.len()>0 && self.resource_copies>0
    }
    pub open spec fn width(self)->nat {
        (self.resource_copies*self.environment_coins.len())*self.host_words.len()
    }
    pub open spec fn coin(self,i:nat)->E {
        self.environment_coins[((i/self.host_words.len())%self.environment_coins.len()) as int]
    }
    pub open spec fn word(self,i:nat)->u16 {
        self.host_words[(i%self.host_words.len()) as int]
    }
    pub open spec fn opening(self,h:History<E,U>,i:nat)->Opening<E,U> {
        (self.coin(i),(self.issue)(h,self.coin(i)))
    }
}

/// All combinations of environment and host tickets occur in each resource
/// block. Repeated entries in either table retain their declared multiplicity.
pub proof fn product_slot<E,U>(p:Plan<E,U>,e:nat,w:nat,k:nat)
    requires p.valid(),e<p.environment_coins.len(),w<p.host_words.len(),k<p.resource_copies,
    ensures ({
        let i=(k*p.environment_coins.len()+e)*p.host_words.len()+w;
        &&& i<p.width() && p.coin(i)==p.environment_coins[e as int] && p.word(i)==p.host_words[w as int]
    }),
{
    let a=p.environment_coins.len(); let b=p.host_words.len();
    let q=k*a+e; let i=q*b+w;
    assert(q<p.resource_copies*a) by(nonlinear_arith)
        requires k<p.resource_copies,e<a,q==k*a+e,a>0;
    assert(i<(p.resource_copies*a)*b) by(nonlinear_arith)
        requires q<p.resource_copies*a,i==q*b+w,w<b,b>0;
    lemma_fundamental_div_mod_converse(i as int,b as int,q as int,w as int);
    lemma_fundamental_div_mod_converse(q as int,a as int,k as int,e as int);
}

pub open spec fn raw<E,U>(h:History<E,U>)->Seq<Row> {h.map(|_:int,m:Marked<E,U>|m.1)}
pub open spec fn public<E,U>(h:History<E,U>)->Seq<Public> {
    h.map(|_:int,m:Marked<E,U>|(m.0.1.signal,m.1.0))
}

/// An authorized signal is deliberately sent by the environment before this
/// response. The host has no argument for its private coin, command or receipt.
pub open spec fn controls<E,U>(p:Plan<E,U>,h:History<E,U>)->app::Schedule {
    app::Schedule {
        send:|_:Seq<app::Wire>,i:nat| {
            let o=p.opening(h,i);
            let (socket,enabled)=(p.host)(public(h),o.1.signal,p.word(i));
            (socket,enabled,p.word(i))
        },
        poll:|_:Seq<Row>,i:nat| p.opening(h,i).1.poll,
    }
}

pub proof fn host_inputs<E,U>(p:Plan<E,U>,a:History<E,U>,b:History<E,U>,i:nat,j:nat)
    requires public(a)==public(b),p.opening(a,i).1.signal==p.opening(b,j).1.signal,p.word(i)==p.word(j),
    ensures (controls(p,a).send)(app::public_history(raw(a)),i)==
        (controls(p,b).send)(app::public_history(raw(b)),j),
{}

/// At a marked prefix each arm supplies its own local ticket list. The raw
/// journal is still checked against the raw projection of that same prefix.
pub type Source<E,U,H,S> = spec_fn(History<E,U>)->app::Source<H,S>;
pub type Target<E,U,K,S> = spec_fn(History<E,U>)->app::Target<K,S>;
pub type L<H,S,E,U> = State<app::Position<S,app::Left<H>>,E,U>;
pub type R<K,S,E,U> = State<app::Position<S,app::Right<K>>,E,U>;

pub open spec fn lift<A,E,U>(local:law::Tickets<A,Row>,h:History<E,U>,p:Plan<E,U>,state:A)
    ->Seq<law::Ticket<State<A,E,U>,Marked<E,U>>>
{
    local(state,raw(h)).map(|i:int,t:law::Ticket<A,Row>| {
        let o=p.opening(h,i as nat);
        match t.1 {
            Some(r)=>((t.0,None),Some((o,r))),
            None=>((t.0,Some(o)),None),
        }
    })
}

pub open spec fn left<E,U,H:RealCheckpoint,S>(data:Source<E,U,H,S>,p:Plan<E,U>)
    ->law::Tickets<L<H,S,E,U>,Marked<E,U>> {
    |s:L<H,S,E,U>,h:History<E,U>|lift(app::source_law(data(h)),h,p,s.0)
}
pub open spec fn right<E,U,K:Checkpoint,S>(data:Target<E,U,K,S>,p:Plan<E,U>)
    ->law::Tickets<R<K,S,E,U>,Marked<E,U>> {
    |s:R<K,S,E,U>,h:History<E,U>|lift(app::target_law(data(h)),h,p,s.0)
}

pub open spec fn source_valid<C:Primitives,E,U,H:RealCheckpoint,S>(data:Source<E,U,H,S>,p:Plan<E,U>)->bool {
    forall|h:History<E,U>|app::source_kernel::<C,H,S>(#[trigger] data(h),controls(p,h),p.width())
}
pub open spec fn target_valid<C:Primitives,E,U,K:Checkpoint,S>(data:Target<E,U,K,S>,policy:&weighted::Policy,p:Plan<E,U>)->bool {
    forall|h:History<E,U>|app::target_kernel::<C,K,S>(#[trigger] data(h),policy,controls(p,h),p.width())
}

pub proof fn source_edge<C:Primitives,E,U,H:RealCheckpoint,S>(
    data:Source<E,U,H,S>,p:Plan<E,U>,s:L<H,S,E,U>,h:History<E,U>,i:int,
)
    requires source_valid::<C,E,U,H,S>(data,p),0<=i<p.width(),
    ensures ({
        let e=data(h)(s.0,raw(h))[i]; let t=left(data,p)(s,h)[i]; let o=p.opening(h,i as nat);
        &&& e.0==t.0.0 && e.1.is_none()==t.1.is_none()
        &&& e.1.is_none() ==> t.0.1==Some(o)
        &&& e.1 matches Some(cert) ==> ({
            let m=t.1.unwrap();
            &&& t.1.is_some() && m.0==o && t.0.1.is_none()
            &&& cert.sound::<C>() && cert.start()==s.0 && cert.end()==t.0.0
            &&& m.1.1.0==o.1.poll && cert.word()==p.word(i as nat)
            &&& app::source_history(t.0.0.1)==raw(h.push(m))
        })
    }),
{
    let ds=data(h);let a=s.0;let q=raw(h);
    app::source_edge::<C,H,S>(ds,controls(p,h),p.width(),a,q,i);
    let e=ds(a,q)[i];let t=left(data,p)(s,h)[i];
    if e.1.is_some() {
        let m=t.1.unwrap();assert(raw(h.push(m)) =~= q.push(m.1));
    }
}

pub proof fn target_edge<C:Primitives,E,U,K:Checkpoint,S>(
    data:Target<E,U,K,S>,policy:&weighted::Policy,p:Plan<E,U>,s:R<K,S,E,U>,h:History<E,U>,i:int,
)
    requires target_valid::<C,E,U,K,S>(data,policy,p),0<=i<p.width(),
    ensures ({
        let e=data(h)(s.0,raw(h))[i]; let t=right(data,p)(s,h)[i];let o=p.opening(h,i as nat);
        &&& e.0==t.0.0 && e.1.is_none()==t.1.is_none()
        &&& e.1.is_none() ==> t.0.1==Some(o)
        &&& e.1 matches Some(cert) ==> ({
            let m=t.1.unwrap();
            &&& t.1.is_some() && m.0==o && t.0.1.is_none()
            &&& cert.sound::<C>(policy) && cert.start()==s.0 && cert.end()==t.0.0
            &&& m.1.1.0==o.1.poll && cert.word()==p.word(i as nat)
            &&& app::target_history(t.0.0.1)==raw(h.push(m))
        })
    }),
{
    let ds=data(h);let a=s.0;let q=raw(h);
    app::target_edge::<C,K,S>(ds,policy,controls(p,h),p.width(),a,q,i);
    let e=ds(a,q)[i];let t=right(data,p)(s,h)[i];
    if e.1.is_some() {
        let m=t.1.unwrap();assert(raw(h.push(m)) =~= q.push(m.1));
    }
}

proof fn widths<C:Primitives,E,U,H:RealCheckpoint,K:Checkpoint,S,T>(
    source:Source<E,U,H,S>,target:Target<E,U,K,T>,policy:&weighted::Policy,p:Plan<E,U>,
)
    requires p.valid(),source_valid::<C,E,U,H,S>(source,p),target_valid::<C,E,U,K,T>(target,policy,p),
    ensures p.width()>0,
        forall|s:L<H,S,E,U>,h:History<E,U>| #[trigger] left(source,p)(s,h).len()==p.width(),
        forall|s:R<K,T,E,U>,h:History<E,U>| #[trigger] right(target,p)(s,h).len()==p.width(),
{
    assert(p.width()>0) by(nonlinear_arith)
        requires p.width()==(p.resource_copies*p.environment_coins.len())*p.host_words.len(),
            p.resource_copies>0,p.environment_coins.len()>0,p.host_words.len()>0;
    assert forall|s:L<H,S,E,U>,h:History<E,U>| #[trigger] left(source,p)(s,h).len()==p.width() by {
        let ds=source(h);assert(ds(s.0,raw(h)).len()==p.width());
    }
    assert forall|s:R<K,T,E,U>,h:History<E,U>| #[trigger] right(target,p)(s,h).len()==p.width() by {
        let ds=target(h);assert(ds(s.0,raw(h)).len()==p.width());
    }
}

/// Two finite observation tables can have the same raw-return histogram while
/// an environment that remembers its own bit accepts opposite outcomes. This
/// is an observation-law example; neither table asserts application reachability.
pub proof fn retained_coin_test(a:Row,b:Row,q:Issue<()>,f:spec_fn(Row)->nat)
    requires a!=b,
    ensures ({
        let l:History<bool,()>=seq![((false,q),a),((true,q),b)];
        let r:History<bool,()>=seq![((false,q),b),((true,q),a)];
        let old=|m:Marked<bool,()>|f(m.1);
        let check=|m:Marked<bool,()>|if m.1==(if m.0.0 {b}else{a}) {1nat}else{0nat};
        &&& law::sum(l,old)==law::sum(r,old)
        &&& law::sum(l,check)==2 && law::sum(r,check)==0
    }),
{
    reveal_with_fuel(law::sum,3);
}

pub open spec fn accepts<A,E,U>(world:law::Tickets<A,Marked<E,U>>,state:A,h:History<E,U>,
    stop:law::Test<Marked<E,U>>,test:law::Test<Marked<E,U>>,missing:law::Missing<A,Marked<E,U>>,n:nat,d:nat)->nat {
    tape::tally(n,d,|t:tape::Tape|tape::run(world,state,h,stop,test,missing,t))
}

/// The stop and final test see the environment's own coins, retained commands,
/// authorized signals, wire and private replies. Missing invocations are charged
/// even when both arms censored the same opening.
pub proof fn compare<C:Primitives,E,U,H:RealCheckpoint,K:Checkpoint,S,T>(
    source:Source<E,U,H,S>,target:Target<E,U,K,T>,policy:&weighted::Policy,p:Plan<E,U>,
    a:app::Position<S,app::Left<H>>,b:app::Position<T,app::Right<K>>,h:History<E,U>,d:nat,
    stop:law::Test<Marked<E,U>>,test:law::Test<Marked<E,U>>,
    lm:law::Missing<L<H,S,E,U>,Marked<E,U>>,rm:law::Missing<R<K,T,E,U>,Marked<E,U>>,
)
    requires p.valid(),source_valid::<C,E,U,H,S>(source,p),target_valid::<C,E,U,K,T>(target,policy,p),
        app::source_history(a.1)==raw(h),app::target_history(b.1)==raw(h),
    ensures ({
        let l=left(source,p);let r=right(target,p);let n=p.width();
        let x=accepts(l,(a,None),h,stop,test,lm,n,d);let y=accepts(r,(b,None),h,stop,test,rm,n,d);
        let z=law::charge(paired_law::couple(l,r),(a,None),(b,None),stop,h,n,d);
        &&& x<=y+z && y<=x+z && z<=law::volume(n,d)
    }),
{
    widths::<C,E,U,H,K,S,T>(source,target,policy,p);
    tape::separate_tapes(left(source,p),right(target,p),(a,None),(b,None),h,stop,test,lm,rm,p.width(),d);
}

/// Exact equality follows if every complete marked row and successor class has
/// the same conditional multiplicity, including the terminal votes on censorship.
pub proof fn identical<C:Primitives,E,U,H:RealCheckpoint,K:Checkpoint,S,T,B>(
    source:Source<E,U,H,S>,target:Target<E,U,K,T>,policy:&weighted::Policy,p:Plan<E,U>,
    a:app::Position<S,app::Left<H>>,b:app::Position<T,app::Right<K>>,h:History<E,U>,d:nat,
    lc:spec_fn(L<H,S,E,U>)->B,rc:spec_fn(R<K,T,E,U>)->B,
    stop:law::Test<Marked<E,U>>,test:law::Test<Marked<E,U>>,
    lm:law::Missing<L<H,S,E,U>,Marked<E,U>>,rm:law::Missing<R<K,T,E,U>,Marked<E,U>>,
)
    requires p.valid(),source_valid::<C,E,U,H,S>(source,p),target_valid::<C,E,U,K,T>(target,policy,p),
        app::source_history(a.1)==raw(h),app::target_history(b.1)==raw(h),lc((a,None))==rc((b,None)),
        forall|x:L<H,S,E,U>,y:R<K,T,E,U>,t:History<E,U>|lc(x)==rc(y) && !stop(t) ==>
            #[trigger] class_law::aligned(left(source,p),right(target,p),x,y,t,lc,rc,lm,rm),
    ensures accepts(left(source,p),(a,None),h,stop,test,lm,p.width(),d)
        ==accepts(right(target,p),(b,None),h,stop,test,rm,p.width(),d),
{
    widths::<C,E,U,H,K,S,T>(source,target,policy,p);
    let l=left(source,p);let r=right(target,p);
    class_law::identical(l,r,(a,None),(b,None),h,lc,rc,stop,test,lm,rm,p.width(),d);
    tape::independent(l,(a,None),h,stop,test,lm,p.width(),d);
    tape::independent(r,(b,None),h,stop,test,rm,p.width(),d);
}

}
