use vstd::prelude::*;
use vstd::set_lib::{lemma_len_subset,lemma_len_union,lemma_map_size_bound};
use crate::{binding_game as g,binding_monitor::{Raw,Query},extraction,finite_oracle as dist,
    nitro_client::{Authority,Initiator},observer,probe::{self,Entry,Pair},setup,signed_origin as origin};

verus! {

// The protected header and the empty external AAD fix exactly these initial
// bytes. Counting all signings with this prefix conservatively includes
// malformed or unrelated payloads. Certificate TBSCertificate DER starts 30.
pub open spec fn report_prefix()->Seq<u8>{seq![132u8,106u8,83u8,105u8,103u8,110u8,97u8,
    116u8,117u8,114u8,101u8,49u8,68u8,161u8,1u8,56u8,34u8,64u8]}
pub open spec fn tagged(m:Seq<u8>)->bool{m.len()>=18 && m.take(18)==report_prefix()}

pub open spec fn inventory(c:Seq<g::Call>)->Set<Seq<u8>> decreases c.len(){
    if c.len()==0 {Set::empty()} else {
        let old=inventory(c.drop_last());match c.last(){
          g::Call::Sign(_,m) if tagged(m)=>old.insert(m),_=>old}
    }
}
proof fn signed(c:Seq<g::Call>,k:Seq<u8>,m:Seq<u8>)
    requires tagged(m),g::tables(c).signed.contains((k,m)),ensures inventory(c).contains(m),
    decreases c.len(),
{
    if c.len()>0{
        let prev=c.drop_last();let tab=g::tables(prev);
        if tab.signed.contains((k,m)){signed(prev,k,m);}
    }
}
proof fn monotonous(c:Seq<g::Call>,n:int)
    requires 0<=n<=c.len(),ensures inventory(c.take(n)).subset_of(inventory(c)),decreases c.len()-n,
{
    if n<c.len(){let prev=c.drop_last();monotonous(prev,n);assert(prev.take(n) =~= c.take(n));}
    else{assert(c.take(n) =~= c);}
}

pub struct Execution{
    pub rows:Seq<Entry>, pub pair:Option<Pair>,pub calls:Seq<g::Call>,pub verify:g::Verify,pub hash:g::Hash256,
}
pub open spec fn aligned(p:Execution,e:Entry)->bool{
    let r=e.report.raw();let t=g::before(p.calls,e.position@);
    t.keys.contains(r.leaf) && (p.verify)(r.leaf,r.input,r.signature)
}
pub open spec fn spare(p:Execution)->Set<[u8;32]>{
    observer::keys(p.rows,|e:Entry|if aligned(p,e){None}else{Some(e.report.nonce)})
}
pub open spec fn hash_miss<N:Initiator>(p:Execution)->bool{
    match p.pair{None=>false,Some(c)=>(p.hash)(c.left@)!=N::digest(c.left@) || (p.hash)(c.right@)!=N::digest(c.right@)}
}

proof fn occurs(xs:Seq<Entry>,n:[u8;32])->(i:int)
    requires probe::nonces(xs).contains(n),ensures 0<=i<xs.len(),xs[i].report.nonce==n,
    decreases xs.len(),
{
    if xs.last().report.nonce==n{xs.len()-1}
    else{let i=occurs(xs.drop_last(),n);assert(xs[i]==xs.drop_last()[i]);i}
}
pub open spec fn representative(xs:Seq<Entry>,m:Seq<u8>)->[u8;32]{
    let i=choose|i:int|0<=i<xs.len() && (#[trigger]xs[i]).report.message@==m;xs[i].report.nonce
}

proof fn identifies(xs:Seq<Entry>,m:Seq<u8>,n:[u8;32])
    requires exists|i:int|0<=i<xs.len() && (#[trigger]xs[i]).report.message@==m,
        forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).report.message@==m ==> xs[i].report.nonce==n,
    ensures representative(xs,m)==n,
{
    let i=choose|i:int|0<=i<xs.len() && (#[trigger]xs[i]).report.message@==m;
    assert(xs[i].report.nonce==n);
}

proof fn message_tag<A:Authority,N:Initiator>(e:Entry)
    requires e.report.sound::<A,N>(e.trial@),ensures tagged(e.report.message@),
{
    reveal(extraction::Report::sound);
    let t=e.trial@;let (a,u)=t.approval.unwrap();let raw=u.raw;
    let (a,now,env,c)=choose|a:A,now:u64,env:crate::attestation_parser::Envelope,c:crate::attestation_document::ParsedClaims|
        #[trigger]origin::verified::<A>(a,now,u.bytes,t.approval.unwrap().0.claims,env,c,raw.leaf)
        && origin::tbs(env.payload@)==raw.input && env.signature@==raw.signature;
    assert(e.report.message@.take(18) =~= report_prefix());
}

pub proof fn quota_or_alarm<A:Authority,N:Initiator>(p:Execution)
    requires probe::associated::<A,N>(p.rows,p.pair,p.calls), !hash_miss::<N>(p),
        !g::lost(p.calls,p.verify,p.hash),
    ensures probe::nonces(p.rows).len()<=inventory(p.calls).len()+spare(p).len(),
{
    if let Some(c)=p.pair{
        let at=c.position@;let q=Query::Compare(c.left@,c.right@);
        assert(g::alarm(g::before(p.calls,at),q,p.verify,p.hash));
        assert(g::lost(p.calls,p.verify,p.hash));
    }
    let xs=p.rows;let cache=inventory(p.calls);
    let f=|m:Seq<u8>|representative(xs,m);let used=cache.map(f);
    assert forall|n:[u8;32]| probe::nonces(xs).contains(n) implies used.union(spare(p)).contains(n) by {
        let i=occurs(xs,n);let e=xs[i];let r=e.report.raw();let k=e.position@;
        if !aligned(p,e){
            observer::marked(xs,|e:Entry|if aligned(p,e){None}else{Some(e.report.nonce)},i);
        }else{
            let q=Query::Verify(r);assert(p.calls[k]==g::Call::Submit(q));
            if !g::before(p.calls,k).signed.contains((r.leaf,r.input)){
                assert(g::alarm(g::before(p.calls,k),q,p.verify,p.hash));assert(g::lost(p.calls,p.verify,p.hash));
            }
            message_tag::<A,N>(e);signed(p.calls.take(k),r.leaf,r.input);monotonous(p.calls,k);
            assert(cache.contains(r.input));
            assert(exists|j:int|0<=j<xs.len() && (#[trigger]xs[j]).report.message@==r.input);
            assert forall|j:int|0<=j<xs.len() && (#[trigger]xs[j]).report.message@==r.input implies xs[j].report.nonce==n by {
                let other=xs[j];
                extraction::common_statement::<A,N>(e.report,other.report,e.trial@,other.trial@);
                assert(probe::clean(xs));
            }
            identifies(xs,r.input,n);
            cache.lemma_map_contains(f,n);
        }
    }
    lemma_len_subset(probe::nonces(xs),used.union(spare(p)));
    lemma_len_union(used,spare(p));lemma_map_size_bound(cache,used,f);
}

pub open spec fn hit(p:Execution,q:nat,s:nat)->nat{if probe::nonces(p.rows).len()>q+s{1}else{0}}
pub open spec fn residual<N:Initiator>(p:Execution,q:nat,s:nat)->bool{
    inventory(p.calls).len()>q || spare(p).len()>s || hash_miss::<N>(p)
}
pub open spec fn cost<N:Initiator>(p:Execution,q:nat,s:nat)->nat{
    if residual::<N>(p,q,s) || g::lost(p.calls,p.verify,p.hash){1}else{0}
}

proof fn weighted<A:Authority,N:Initiator>(ps:dist::Law<Execution>,q:nat,s:nat)
    requires forall|i:int|0<=i<ps.len() && (#[trigger]ps[i]).1>0 ==> probe::associated::<A,N>(ps[i].0.rows,ps[i].0.pair,ps[i].0.calls),
    ensures dist::expectation(ps,|p:Execution|hit(p,q,s))<=dist::expectation(ps,|p:Execution|cost::<N>(p,q,s)),
    decreases ps.len(),
{
    let f=|p:Execution|hit(p,q,s);let h=|p:Execution|cost::<N>(p,q,s);
    if ps.len()>0{
        let prev=ps.drop_last();let (p,w)=ps.last();
        assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies
            probe::associated::<A,N>(prev[i].0.rows,prev[i].0.pair,prev[i].0.calls) by{assert(prev[i]==ps[i]);}
        weighted::<A,N>(prev,q,s);
        if w>0 && h(p)==0{assert(probe::associated::<A,N>(p.rows,p.pair,p.calls));quota_or_alarm::<A,N>(p);}
        assert(w*f(p)<=w*h(p)) by(nonlinear_arith) requires w==0 || f(p)<=h(p),w>=0nat;
        assert(dist::expectation(ps,f)==dist::expectation(prev,f)+w*f(p));
        assert(dist::expectation(ps,h)==dist::expectation(prev,h)+w*h(p));
    }
}

// A whole run is charged once, regardless of how many checked messages were
// new or repeated. The physical probabilities and game realization are inputs.
pub proof fn threshold_gap<A:Authority,N:Initiator>(source:dist::Law<Seq<setup::Trial>>, ideal:dist::Law<Execution>,q:nat,s:nat)
    requires dist::weight(source)>0,dist::weight(ideal)>0,q+s<=usize::MAX,
        forall|i:int|0<=i<ideal.len() && (#[trigger]ideal[i]).1>0 ==> probe::associated::<A,N>(ideal[i].0.rows,ideal[i].0.pair,ideal[i].0.calls),
    ensures ({
        let r=dist::weight(source);let i=dist::weight(ideal);
        let a=dist::expectation(source,|ts:Seq<setup::Trial>|if observer::keys(ts,|t:setup::Trial|observer::approved(t)).len()>q+s {1nat}else{0nat});
        let b=dist::expectation(ideal,|p:Execution|hit(p,q,s));let c=dist::expectation(ideal,|p:Execution|cost::<N>(p,q,s));
        &&& b<=c
        &&& (if a*i>c*r {a*i-c*r}else{0int})<=if a*i>b*r {a*i-b*r}else{b*r-a*i}
    }),
{
    weighted::<A,N>(ideal,q,s);
    let f=|p:Execution|hit(p,q,s);let h=|p:Execution|cost::<N>(p,q,s);
    vstd::arithmetic::mul::lemma_mul_inequality(dist::expectation(ideal,f) as int,
        dist::expectation(ideal,h) as int,dist::weight(source) as int);
}
pub open spec fn source_hits(ts:Seq<setup::Trial>,k:nat)->nat{
    if observer::keys(ts,|t:setup::Trial|observer::approved(t)).len()>k {1} else {0}
}
pub open spec fn game_bit(p:Execution)->nat{if g::lost(p.calls,p.verify,p.hash){1}else{0}}
pub open spec fn residual_bit<N:Initiator>(p:Execution,q:nat,s:nat)->nat{if residual::<N>(p,q,s){1}else{0}}

proof fn arithmetic(r:nat,i:nat,a:nat,b:nat,loss:nat,u:nat,num:nat,den:nat)
    requires r>0,i>0,den>0,b<=loss+u,loss*den<=i*num,
    ensures (if a*i>=b*r {a*i-b*r}else{b*r-a*i})*den + u*r*den + num*r*i >= a*i*den,
{
    vstd::arithmetic::mul::lemma_mul_inequality(b as int,(loss+u) as int,(r*den) as int);
    vstd::arithmetic::mul::lemma_mul_inequality((loss*den) as int,(i*num) as int,r as int);
    let gap=if a*i>=b*r {a*i-b*r}else{b*r-a*i};
    assert(a*i<=gap+b*r);
    vstd::arithmetic::mul::lemma_mul_inequality((a*i) as int,(gap+b*r) as int,den as int);
    assert(gap*den+u*r*den+num*r*i>=a*i*den) by(nonlinear_arith)
        requires b*(r*den)<=(loss+u)*(r*den),loss*den*r<=i*num*r,
            a*i*den<=(gap+b*r)*den;
}

// num/den is an upper bound for the one shared game event in this entire
// reduction, after establishing its game marginal and resource ceilings.
pub proof fn single_game_floor<A:Authority,N:Initiator>(source:dist::Law<Seq<setup::Trial>>,ideal:dist::Law<Execution>,
    q:nat,s:nat,num:nat,den:nat)
    requires dist::weight(source)>0,dist::weight(ideal)>0,q+s<=usize::MAX,den>0,
        forall|i:int|0<=i<ideal.len() && (#[trigger]ideal[i]).1>0 ==> probe::associated::<A,N>(ideal[i].0.rows,ideal[i].0.pair,ideal[i].0.calls),
        dist::expectation(ideal,|p:Execution|game_bit(p))*den<=dist::weight(ideal)*num,
    ensures ({
        let r=dist::weight(source);let i=dist::weight(ideal);
        let a=dist::expectation(source,|ts:Seq<setup::Trial>|source_hits(ts,q+s));
        let b=dist::expectation(ideal,|p:Execution|hit(p,q,s));
        let u=dist::expectation(ideal,|p:Execution|residual_bit::<N>(p,q,s));
        let gap=if a*i>=b*r {a*i-b*r}else{b*r-a*i};
        &&& gap*den+u*r*den+num*r*i>=a*i*den
        &&& a*i*den>u*r*den+num*r*i ==> gap>0
    }),
{
    weighted::<A,N>(ideal,q,s);
    let c=|p:Execution|cost::<N>(p,q,s);let g=|p:Execution|game_bit(p);
    let u=|p:Execution|residual_bit::<N>(p,q,s);
    crate::online_distribution::expectation_bound(ideal,c,g,u);
    arithmetic(dist::weight(source),dist::weight(ideal),dist::expectation(source,|ts:Seq<setup::Trial>|source_hits(ts,q+s)),
        dist::expectation(ideal,|p:Execution|hit(p,q,s)),dist::expectation(ideal,g),dist::expectation(ideal,u),num,den);
}
}
