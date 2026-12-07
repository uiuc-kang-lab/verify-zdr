use super::*;
use confined_boundary::client;
use owned_application::Checkpoint as RealCheckpoint;
use committed_application::Checkpoint;
use handoff_calibration::stopped_response_composition::{self as stopped,Classified,Cause};
use committed_application::response_observation_bound::{View as ResponseView,Wire,Private};

verus! {

pub enum Category { WrongOffer, MatchedEmpty, OtherPublic, Private, Unmatched, Residual, Agree }

// A bridge from a retained application's two journals. Only the application-side
// certified constructor ascribes a specific response cause in an application claim.
pub ghost struct Evidence {
    pub left: Seq<ResponseView>,
    pub right: Seq<ResponseView>,
    pub reason: Category,
}

pub enum Orientation { RealFirst, CommittedFirst }
pub type JournalLink<X,H,K> = spec_fn(X)->Option<Classified<H,K>>;

pub open spec fn category(reason:Cause)->Category {
    match reason {
        Cause::WrongOffer=>Category::WrongOffer, Cause::MatchedEmpty=>Category::MatchedEmpty,
        Cause::OtherPublic=>Category::OtherPublic, Cause::Private=>Category::Private,
        Cause::Unmatched=>Category::Unmatched, Cause::Agree=>Category::Agree,
    }
}
pub open spec fn evidence<C:client::Primitives,H:RealCheckpoint,K:Checkpoint>(
    s:Classified<H,K>,order:Orientation,
)->Evidence {
    let reason=category(s.cause::<C>());
    match order {
        Orientation::RealFirst=>Evidence { left:s.lv(),right:s.rv(),reason },
        Orientation::CommittedFirst=>Evidence { left:s.rv(),right:s.lv(),reason },
    }
}
pub open spec fn attachments<C:client::Primitives,H:RealCheckpoint,K:Checkpoint,X>(
    lookup:JournalLink<X,H,K>,order:Orientation,
)->spec_fn(X)->Option<Evidence> {
    |x:X| match lookup(x) { Some(s)=>Some(evidence::<C,H,K>(s,order)), None=>None }
}

// Both worlds use the same projection of their own actual run. A public wire
// extraction receives only the previous host history, current signal and public reply.
// Sample selection and private extraction may use the environment's own observations.
#[verifier::reject_recursive_types(P)]
pub struct Projection<P> {
    pub sample:spec_fn(History<P>,Round<P>)->bool,
    pub wire:spec_fn(HostHistory<P>,Bytes,P)->Wire,
    pub private:spec_fn(History<P>,Round<P>)->Private,
}
pub open spec fn projected<P>(past:History<P>,f:Projection<P>)->Seq<ResponseView>
    decreases past.len(),
{
    if past.len()==0 { Seq::empty() } else {
        let prev=past.drop_last(); let row=past.last(); let trace=projected(prev,f);
        if (f.sample)(prev,row) {
            trace.push(((f.wire)(host_history(prev),row.signal,row.public),(f.private)(prev,row)))
        } else {trace}
    }
}

pub open spec fn common<P>(a:History<P>,b:History<P>)->nat
    decreases a.len(),
{
    if a.len()==0 || b.len()==0 || a[0]!=b[0] {0} else {1+common(a.skip(1),b.skip(1))}
}
pub proof fn common_prefix<P>(a:History<P>,b:History<P>)
    ensures ({let k=common(a,b);
        &&& k<=a.len() && k<=b.len() && a.take(k as int)==b.take(k as int)
        &&& k<a.len() && k<b.len() ==> a[k as int]!=b[k as int]
        &&& a==b ==> k==a.len()
    }),
    decreases a.len(),
{
    if a.len()>0 && b.len()>0 && a[0]==b[0] {
        let x=a.skip(1); let y=b.skip(1); common_prefix(x,y);
        let k=common(x,y) as int;
        assert(a.take(k+1) =~= seq![a[0]]+x.take(k));
        assert(b.take(k+1) =~= seq![b[0]]+y.take(k));
        if k<x.len() {assert(x[k]==a[k+1]);}
        if k<y.len() {assert(y[k]==b[k+1]);}
    } else {assert(a.take(0) =~= b.take(0));}
}

pub open spec fn through<P>(h:History<P>,k:nat)->History<P> {
    if k<h.len(){h.take(k as int+1)}else{h}
}

pub open spec fn row_kind<P>(a:History<P>,b:History<P>,f:Projection<P>,e:Option<Evidence>)->Category {
    if a==b {Category::Agree} else {
        let k=common(a,b); let x=through(a,k); let y=through(b,k);
        match e {
            Some(z) if z.left==projected(x,f) && z.right==projected(y,f) && z.left!=z.right => {
                let paired=k<a.len() && k<b.len();
                let public=paired && (a[k as int].public!=b[k as int].public || a[k as int].signal!=b[k as int].signal);
                match z.reason {
                    Category::WrongOffer if public=>Category::WrongOffer,
                    Category::MatchedEmpty if public=>Category::MatchedEmpty,
                    Category::OtherPublic if public=>Category::OtherPublic,
                    Category::Private if paired && !public && a[k as int].private!=b[k as int].private=>Category::Private,
                    Category::Unmatched=>Category::Unmatched,
                    _=>Category::Residual,
                }
            },
            _=>Category::Residual,
        }
    }
}

proof fn last_sample<P>(h:History<P>,k:nat,f:Projection<P>)
    requires k<h.len(),
    ensures ({
        let before=projected(h.take(k as int),f);let after=projected(through(h,k),f);
        &&& before.is_prefix_of(after) && after.len()<=before.len()+1
    }),
{
    let part=through(h,k);
    assert(part.drop_last() =~= h.take(k as int));
    let before=projected(h.take(k as int),f);
    if (f.sample)(part.drop_last(),part.last()) {
        assert(before =~= projected(part,f).take(before.len() as int));
    }
}

// A response charge refers to the first unequal full round. The local coverage
// evidence also binds the actual socket, recorded decision, prefix and game return.
pub proof fn first_response<C:client::Primitives,H:RealCheckpoint,K:Checkpoint,P>(
    a:History<P>,b:History<P>,f:Projection<P>,s:Classified<H,K>,order:Orientation,
)
    ensures ({
        let k=common(a,b);
        let t=first_response_kind::<C,H,K,P>(a,b,f,s,order);
        let i=s.first_index() as int;
        &&& k<=a.len() && k<=b.len() && a.take(k as int)==b.take(k as int)
        &&& (t==Category::Agree)==(a==b)
        &&& (s.lv()==s.rv() && a!=b) ==> t==Category::Residual
        &&& projected(a.take(k as int),f)==projected(b.take(k as int),f)
        &&& (t==Category::WrongOffer || t==Category::MatchedEmpty) ==> ({
            &&& k<a.len() && k<b.len()
            &&& a[k as int].public!=b[k as int].public || a[k as int].signal!=b[k as int].signal
            &&& i==projected(a.take(k as int),f).len()
            &&& evidence::<C,H,K>(s,order).left==projected(through(a,k),f)
            &&& evidence::<C,H,K>(s,order).right==projected(through(b,k),f)
            &&& s.covered::<C>(i)
            &&& (t==Category::WrongOffer)==(!s.matches(i))
            &&& (t==Category::MatchedEmpty)==(s.matches(i) && s.trial.b.rows()[i].bytes.len()==0)
            &&& s.trial.a.rows()[i].bytes!=s.trial.b.rows()[i].bytes
            &&& s.trial.b.rows()[i]==s.evidence[i].unwrap().record.cut()
        })
    }),
{
    common_prefix(a,b);
    stopped::first_event::<C,H,K>(s);
    committed_application::response_observation_bound::first_cut(s.lv(),s.rv());
    let k=common(a,b);let i=s.first_index() as int;
    let past=projected(a.take(k as int),f);
    let e=evidence::<C,H,K>(s,order);
    let tag=first_response_kind::<C,H,K,P>(a,b,f,s,order);
    if tag==Category::WrongOffer || tag==Category::MatchedEmpty {
        last_sample(a,k,f);
        last_sample(b,k,f);
        match order {Orientation::RealFirst=>{},Orientation::CommittedFirst=>{}}
        if i<past.len() {
            assert(e.left.take(past.len() as int)[i]==e.left[i]);
            assert(e.right.take(past.len() as int)[i]==e.right[i]);
            assert(e.left[i]==e.right[i]);
            assert(false);
        }
    }
}

pub open spec fn first_response_kind<C:client::Primitives,H:RealCheckpoint,K:Checkpoint,P>(
    a:History<P>,b:History<P>,f:Projection<P>,s:Classified<H,K>,order:Orientation,
)->Category {
    row_kind(a,b,f,Some(evidence::<C,H,K>(s,order)))
}

pub open spec fn history<S,C,P,U,A>(world:World<S,C,P,U,A>,t:Trial<S,C,P,U,A>)->History<P> {
    run(world,t.env,t.host,t.state,Seq::empty(),t.tape)
}
pub type Side<S,R,C,T,P,U,A> = Pair<S,R,C,T,P,U,A>;
pub type Bind<S,R,C,T,P,U,A> = spec_fn(Side<S,R,C,T,P,U,A>)->Option<Evidence>;
pub open spec fn classify<S,R,C,T,P,U,A>(l:World<S,C,P,U,A>,r:World<R,T,P,U,A>,
    f:Projection<P>,link:Bind<S,R,C,T,P,U,A>,p:Side<S,R,C,T,P,U,A>)->Category {
    row_kind(history(l,ltrial(p)),history(r,rtrial(p)),f,link(p))
}

pub open spec fn mass<X>(rows:Law<X>,class:spec_fn(X)->Category,reason:Category)->nat {
    expectation(rows,|x:X| if class(x)==reason {1nat}else{0nat})
}
pub open spec fn response<X>(rows:Law<X>,class:spec_fn(X)->Category)->nat {
    mass(rows,class,Category::WrongOffer)+mass(rows,class,Category::MatchedEmpty)
        +mass(rows,class,Category::OtherPublic)+mass(rows,class,Category::Private)+mass(rows,class,Category::Unmatched)
}
pub open spec fn budget<X>(rows:Law<X>,class:spec_fn(X)->Category)->nat {
    response(rows,class)+mass(rows,class,Category::Residual)
}

// Keep every submitted pair and multiplicity in the whole game. This additional
// projection extracts only the attached stopped subtrials for the local theorem.
pub open spec fn retained<X,H:RealCheckpoint,K:Checkpoint>(rows:Law<X>,lookup:JournalLink<X,H,K>)
    ->Law<Classified<H,K>> decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (p,w)=rows.last(); let rest=retained(rows.drop_last(),lookup);
        match lookup(p) {Some(s)=>rest.push((s,w)),None=>rest}
    }
}
pub proof fn local_cost<C:client::Primitives,H:RealCheckpoint,K:Checkpoint,S,R,E,T,P,U,A>(
    left:World<S,E,P,U,A>,right:World<R,T,P,U,A>,rows:Law<Side<S,R,E,T,P,U,A>>,
    f:Projection<P>,lookup:JournalLink<Side<S,R,E,T,P,U,A>,H,K>,order:Orientation,key:Cause,
)
    requires key!=Cause::Agree,
    ensures ({
        let link=attachments::<C,H,K,_>(lookup,order);
        let class=|p|classify(left,right,f,link,p);
        mass(rows,class,category(key))<=stopped::incurred::<C,H,K>(retained(rows,lookup),key)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows.drop_last(),f,lookup,order,key);
        let (p,w)=rows.last(); let a=history(left,ltrial(p));let b=history(right,rtrial(p));
        let prefix=retained(rows.drop_last(),lookup);
        let link=attachments::<C,H,K,_>(lookup,order);
        match lookup(p) {
            Some(s)=>{
                let tagged=retained(rows,lookup);
                assert(tagged.drop_last() =~= prefix);
                let tag=classify(left,right,f,link,p);
                if tag==category(key) {
                    match order {Orientation::RealFirst=>{},Orientation::CommittedFirst=>{}}
                    match key {
                        Cause::WrongOffer=>{}, Cause::MatchedEmpty=>{}, Cause::OtherPublic=>{},
                        Cause::Private=>{}, Cause::Unmatched=>{}, Cause::Agree=>{},
                    }
                    assert(s.cause::<C>()==key);
                }
            },
            None=>{assert(row_kind(a,b,f,None)==Category::Residual || a==b);}
        }
    }
}

pub proof fn accounted_cost<C:client::Primitives,H:RealCheckpoint,K:Checkpoint,S,R,E,T,P,U,A>(
    left:World<S,E,P,U,A>,right:World<R,T,P,U,A>,rows:Law<Side<S,R,E,T,P,U,A>>,
    f:Projection<P>,lookup:JournalLink<Side<S,R,E,T,P,U,A>,H,K>,order:Orientation,
)
    ensures ({
        let link=attachments::<C,H,K,_>(lookup,order); let class=|p|classify(left,right,f,link,p);
        response(rows,class)<=stopped::loss::<C,H,K>(retained(rows,lookup))
    }),
{
    local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows,f,lookup,order,Cause::WrongOffer);
    local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows,f,lookup,order,Cause::MatchedEmpty);
    local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows,f,lookup,order,Cause::OtherPublic);
    local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows,f,lookup,order,Cause::Private);
    local_cost::<C,H,K,S,R,E,T,P,U,A>(left,right,rows,f,lookup,order,Cause::Unmatched);
}

pub proof fn partition<S,R,C,T,P,U,A>(l:World<S,C,P,U,A>,r:World<R,T,P,U,A>,
    rows:Law<Side<S,R,C,T,P,U,A>>,f:Projection<P>,link:Bind<S,R,C,T,P,U,A>)
    ensures ({let c=|p:Side<S,R,C,T,P,U,A>|classify(l,r,f,link,p);
        &&& shared_bit::loss(l,r,rows)==budget(rows,c)
        &&& budget(rows,c)+mass(rows,c,Category::Agree)==weight(rows)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (p,w)=rows.last();
        let lt=ltrial(p);let rt=rtrial(p);
        let a=history(l,lt); let b=history(r,rt);
        exact_first(l,r,p.env,p.host,p.left,p.right,Seq::empty(),lt.tape,rt.tape);
        common_prefix(a,b);
        partition(l,r,rows.drop_last(),f,link);
        let c=classify(l,r,f,link,p);
        assert((c==Category::Agree)==(a==b));
        match cause(l,r,p) {None=>{},Some(Difference::Public)=>{},Some(Difference::Private)=>{}}
        match c {Category::Agree=>{}, Category::WrongOffer=>{}, Category::MatchedEmpty=>{},
            Category::OtherPublic=>{},Category::Private=>{},Category::Unmatched=>{},Category::Residual=>{}}
    }
}

}
