/// Public callers and trusted-client draws in the first differing issuer approval.
pub mod client_challenge_exposure {
use super::*;
use crate::{client_draw_sampling as sampler,challenge_sampling as fair,issuer_offer_origin as origin};
use confined_boundary::{nitro_client::{Authority,Initiator,Attested},policy};
use public_context::{self as pc,Issuer,Mode};
use packet_environment::PacketPort;
verus! {
pub type Tape=Seq<nat>;
pub struct Draw{pub index:nat,pub before:Seq<origin::Issuance>,pub calls:Seq<sampler::Call>,pub raw:Seq<u8>}
pub struct Started{nonce:[u8;32],draw:Ghost<Draw>}
impl Started{
    pub closed spec fn nonce(&self)->[u8;32]{self.nonce}
    pub closed spec fn draw(&self)->Draw{self.draw@}
}
pub struct Pending {before:Ghost<Seq<origin::Issuance>>,index:Ghost<nat>}
impl Pending{
    pub closed spec fn before(&self)->Seq<origin::Issuance>{self.before@}
    pub closed spec fn index(&self)->nat{self.index@}
}
pub struct Cursor{used:Ghost<nat>}
impl Cursor{
    pub closed spec fn used(&self)->nat{self.used@}
    pub fn new()->(c:Self) ensures c.used()==0,{Self{used:Ghost(0)}}
    // Reserve the ordinal and freeze the publication ledger before asking the RNG.
    pub fn begin(&mut self,ledger:&origin::Ledger)->(p:Pending)
        ensures p.index()==old(self).used(),p.before()==ledger.history(),final(self).used()==old(self).used()+1,
    {let p=Pending{before:Ghost(ledger.history()),index:self.used};self.used=Ghost(self.used@+1);p}
}
// Failed reads leave no Started handle; a successful native relation consumes its reservation.
pub fn returned(nonce:[u8;32],pending:Pending,Ghost(calls):Ghost<Seq<sampler::Call>>,
    Ghost(raw):Ghost<Seq<u8>>)->(s:Started)
    requires sampler::fill(32,calls,raw)==Some((nonce@,raw.skip(32))),
    ensures s.draw()==(Draw{index:pending.index(),before:pending.before(),calls,raw}),s.nonce()==nonce,
        s.nonce()@==raw.take(32),sampler::complete(32,calls),
{
    proof{sampler::exact_fill(32,calls,raw);}
    Started{nonce,draw:Ghost(Draw{index:pending.index(),before:pending.before(),calls,raw})}
}
/// A single successful 32-byte return in the native reader relation.
pub fn full_read(nonce:[u8;32],pending:Pending)->(s:Started)
    ensures s.draw().index==pending.index(),s.draw().before==pending.before(),s.nonce()==nonce,
        s.draw().raw==nonce@ && sampler::fill(32,s.draw().calls,s.draw().raw)==Some((nonce@,Seq::<u8>::empty())),
{
    let ghost log=sampler::single(32);
    proof{
        reveal_with_fuel(sampler::complete,2);sampler::exact_fill(32,log,nonce@);
        assert(nonce@.take(32) =~= nonce@);assert(nonce@.skip(32) =~= Seq::empty());
    }
    returned(nonce,pending,Ghost(log),Ghost(nonce@))
}
pub struct Observed{pub visit:origin::Visit,pub source:Option<Draw>}
pub fn use_draw<I:Issuer,A:Authority,N:Initiator,P:PacketPort>(
    s:Started,issuer:&mut I,book:&mut pc::Challenges,driver:&mut query_driver::Driver,queue:&mut query_driver::PublicQueue,
    port:&mut packet_reduction::Sealed<P>,journal:&mut pc::Journal<P::State>,mode:Mode,expected:policy::Policy,
    req:u32,rsp:u32,received:&[u8],primitives:&mut Attested<A,N>,first:&mut [u8;48],ledger:&mut origin::Ledger,auditor:&A)
    ->(r:(origin::Check<N::Handshake>,Ghost<Observed>))
    requires old(journal).linked(old(driver),old(queue),old(port)),old(journal).rows@.len()==0,old(journal).orders@.len()==0,
        old(port).state().words.len()>=mode.before_context()+2,forall|input:Seq<u8>| #[trigger] I::digest(input)==N::digest(input),
        old(ledger).sound::<I,A>(),old(ledger).audited::<A,N>(),
    ensures r.1@.source==Some(s.draw()),r.1@.visit.qualified::<A,N>(),final(ledger).audited::<A,N>(),
        final(ledger).visits()==old(ledger).visits().push(r.1@.visit),
        match r.0{origin::Check::Approved(o,_,g)=>r.1@.visit.attempt==Some(g@) && g@.before==old(ledger).history()
            && o.claim.challenge==s.nonce() && g@.entry.offered==o,_=>r.1@.visit.attempt is None},
{
    let c=origin::check(issuer,book,driver,queue,port,journal,&s.nonce,mode,expected,req,rsp,received,primitives,first,ledger,auditor);
    let ghost visit=ledger.visits().last();
    proof{if let origin::Check::Approved(o,_,_)=&c{assert(o.claim.challenge =~= s.nonce);}}
    (c,Ghost(Observed{visit,source:Some(s.draw@)}))
}
pub struct Outcome{pub visits:Seq<Observed>,pub replay:confined_boundary::binding_game::Replay}
impl Outcome{
    pub open spec fn trial(self)->origin::Trial{origin::Trial{tape:self.visits.map(|_:int,t:Observed|t.visit),weight:1,replay:self.replay}}
}
pub struct Policy{
    // This function gets neither the next candidate nor any suffix, even if the scheduler will later see it.
    pub snapshot:spec_fn(Tape)->Option<Seq<origin::Issuance>>,
    pub finish:spec_fn(Tape)->Outcome,
}
pub open spec fn ranks(es:Seq<origin::Issuance>)->Tape{es.map(|_:int,e:origin::Issuance|fair::rank(e.offered.claim.challenge@))}
pub open spec fn candidates(p:Policy,h:Tape)->Tape{match (p.snapshot)(h){None=>Seq::empty(),Some(es)=>ranks(es)}}
pub open spec fn valid_prefix(s:Tape,m:nat)->bool{forall|i:int|0<=i<s.len() ==> (#[trigger]s[i])<m}
pub open spec fn hit(p:Policy,h:Tape,x:nat)->bool{candidates(p,h).contains(x)}
pub open spec fn exposed(p:Policy,s:Tape,start:nat)->bool{
    exists|i:int|start<=i<s.len() && #[trigger] hit(p,s.take(i),s[i])
}
pub enum Cause{Other,Caller,Unlinked,AfterDraw,Exposed}
pub open spec fn linked(p:Policy,s:Tape,d:Draw,x:origin::ApprovalAt)->bool{
    let j=d.index as int;
    &&& j<s.len()
    &&& (p.snapshot)(s.take(j))==Some(d.before)
    &&& d.before.len()<=x.before.len() && x.before.take(d.before.len() as int)==d.before
    &&& d.raw.len()>=32 && d.raw.take(32)==fair::bytes(s[j],32)
    &&& sampler::fill(32,d.calls,d.raw)==Some((x.entry.offered.claim.challenge@,d.raw.skip(32)))
}
pub open spec fn ordered(o:Outcome,i:int,d:Draw)->bool{
    forall|j:int|0<=j<i ==> match (#[trigger]o.visits[j]).source{Some(earlier)=>earlier.index<d.index,None=>true}
}
pub open spec fn why<A:Authority,N:Initiator>(p:Policy,s:Tape)->Cause{
    let out=(p.finish)(s);let t=out.trial();
    if t.bucket::<A,N>()!=origin::Kind::EarlierChallenge{Cause::Other}else{
        let i=origin::first(t.tape).unwrap();let x=t.tape[i].attempt.unwrap();
        match out.visits[i].source {None=>Cause::Caller,Some(d)=>{
            if !ordered(out,i,d) || !linked(p,s,d,x){Cause::Unlinked}
            else if hit(p,s.take(d.index as int),s[d.index as int]){Cause::Exposed}else{Cause::AfterDraw}
        }}
    }
}
pub proof fn prior<A:Authority,N:Initiator>(p:Policy,s:Tape,m:nat)
    requires valid_prefix(s,m),m<=fair::space(),(p.finish)(s).trial().well::<A,N>(),
    ensures (why::<A,N>(p,s)==Cause::Other)==((p.finish)(s).trial().bucket::<A,N>()!=origin::Kind::EarlierChallenge),
        why::<A,N>(p,s)==Cause::Exposed ==> exposed(p,s,0),
        (why::<A,N>(p,s)==Cause::Exposed || why::<A,N>(p,s)==Cause::AfterDraw) ==> ({
            let o=(p.finish)(s);let t=o.trial();let i=origin::first(t.tape).unwrap();let x=t.tape[i].attempt.unwrap();
            let d=o.visits[i].source.unwrap();o.visits[i].source is Some && ordered(o,i,d) && linked(p,s,d,x)
            && x.entry.offered.claim.challenge@==fair::bytes(s[d.index as int],32)
        }),
        why::<A,N>(p,s)==Cause::AfterDraw ==> ({
            let o=(p.finish)(s);let t=o.trial();let i=origin::first(t.tape).unwrap();let x=t.tape[i].attempt.unwrap();
            let d=o.visits[i].source.unwrap();
            &&& linked(p,s,d,x)
            &&& exists|j:int|d.before.len()<=j<x.before.len()
                && (#[trigger] x.before[j]).offered.claim.challenge==x.entry.offered.claim.challenge
        }),
{
    let o=(p.finish)(s);let t=o.trial();if t.bucket::<A,N>()!=origin::Kind::EarlierChallenge{return;}
    origin::earliest(t.tape);let i=origin::first(t.tape).unwrap();let x=t.tape[i].attempt.unwrap();
    assert(t.tape[i]==o.visits[i].visit);assert(t.tape[i].qualified::<A,N>());
    let d=match o.visits[i].source{None=>return,Some(d)=>d};if !ordered(o,i,d) || !linked(p,s,d,x){return;}
    let j=d.index as int;let h=s.take(j);let n=s[j];
    assert(s[j]<m);sampler::exact_fill(32,d.calls,d.raw);fair::rank_roundtrip(n,32);
    assert(fair::rank(x.entry.offered.claim.challenge@)==n);
    if hit(p,h,n){assert(exposed(p,s,0));return;}
    let k=match x.classify::<A,N>(){origin::Incident::Prior(k)=>k,_=>{assert(false);return;}};
    assert(x.valid::<A,N>(x.classify::<A,N>()));let c=x.before[k].offered.claim.challenge;
    assert(c@==x.entry.offered.claim.challenge@);assert(c =~= x.entry.offered.claim.challenge);
    if k<d.before.len(){assert(d.before[k]==x.before[k]);assert(ranks(d.before)[k]==n);assert(hit(p,h,n));}
    assert(exists|j:int|d.before.len()<=j<x.before.len() && (#[trigger] x.before[j]).offered.claim.challenge==x.entry.offered.claim.challenge);
}
pub open spec fn tapes(m:nat,h:Tape,q:nat)->Seq<Tape>
    decreases q,0nat,0nat,
{if q==0{seq![h]}else{rows(m,h,(q-1) as nat,m)}}
pub open spec fn rows(m:nat,h:Tape,r:nat,n:nat)->Seq<Tape>
    decreases r,1nat,n,
{if n==0{Seq::empty()}else{let k=(n-1) as nat;rows(m,h,r,k)+tapes(m,h.push(k),r)}}
pub open spec fn mass(xs:Seq<Tape>,event:spec_fn(Tape)->bool)->nat decreases xs.len(){
    if xs.len()==0{0}else{mass(xs.drop_last(),event)+if event(xs.last()){1nat}else{0nat}}
}
proof fn add(a:Seq<Tape>,b:Seq<Tape>,f:spec_fn(Tape)->bool)
    ensures mass(a+b,f)==mass(a,f)+mass(b,f),
    decreases b.len(),
{if b.len()==0{assert(a+b =~= a);}else{assert((a+b).drop_last() =~= a+b.drop_last());add(a,b.drop_last(),f);}}
pub open spec fn below(m:nat,h:Tape,r:nat,s:Tape)->bool{
    s.len()==h.len()+r && s.take(h.len() as int)==h && valid_prefix(s,m)
}
pub open spec fn exact(p:Policy,m:nat,h:Tape,q:nat)->nat decreases q,0nat,0nat,
{if q==0{0}else{cases(p,m,h,(q-1) as nat,m)}}
pub open spec fn cases(p:Policy,m:nat,h:Tape,r:nat,n:nat)->nat decreases r,1nat,n,
{if n==0{0}else{let x=(n-1) as nat;cases(p,m,h,r,x)+
    if hit(p,h,x){fair::power(m,r)}else{exact(p,m,h.push(x),r)}}}
pub proof fn cylinder(p:Policy,m:nat,h:Tape,q:nat)
    requires valid_prefix(h,m),
    ensures tapes(m,h,q).len()==fair::power(m,q),
        forall|j:int|0<=j<tapes(m,h,q).len() ==> below(m,h,q,#[trigger] tapes(m,h,q)[j]),
        mass(tapes(m,h,q),|s:Tape|exposed(p,s,h.len()))==exact(p,m,h,q),
    decreases q,0nat,0nat,
{
    let xs=tapes(m,h,q);let f=|s:Tape|exposed(p,s,h.len());
    if q==0{
        assert(!exposed(p,h,h.len()));assert(xs.len()==1);assert(xs.drop_last() =~= Seq::empty());
        assert(xs.last()==h);assert(h.take(h.len() as int) =~= h);assert(!f(xs.last()));
        assert(mass(xs.drop_last(),f)==0);assert(mass(xs,f)==0);assert(exact(p,m,h,q)==0);
    }else{
        let r=(q-1) as nat;partition(p,m,h,r,m);assert(q==r+1);assert(exact(p,m,h,q)==cases(p,m,h,r,m));
        assert(xs==rows(m,h,r,m));assert(mass(rows(m,h,r,m),f)==cases(p,m,h,r,m));
    }
}
proof fn equal_mass(xs:Seq<Tape>,f:spec_fn(Tape)->bool,g:spec_fn(Tape)->bool)
    requires forall|i:int|0<=i<xs.len() ==> f(#[trigger]xs[i])==g(xs[i]),
    ensures mass(xs,f)==mass(xs,g),
    decreases xs.len(),
{if xs.len()>0{let a=xs.drop_last();assert forall|i:int|0<=i<a.len() implies f(#[trigger]a[i])==g(a[i]) by{assert(a[i]==xs[i]);}
    equal_mass(a,f,g);}}
proof fn all(xs:Seq<Tape>) ensures mass(xs,|_:Tape|true)==xs.len(),decreases xs.len(),
{if xs.len()>0{all(xs.drop_last());}}
proof fn partition(p:Policy,m:nat,h:Tape,r:nat,n:nat)
    requires valid_prefix(h,m),n<=m,
    ensures rows(m,h,r,n).len()==n*fair::power(m,r),
        forall|j:int|0<=j<rows(m,h,r,n).len() ==> below(m,h,r+1,#[trigger] rows(m,h,r,n)[j]),
        mass(rows(m,h,r,n),|s:Tape|exposed(p,s,h.len()))==cases(p,m,h,r,n),
    decreases r,1nat,n,
{
    let prev=|s:Tape|exposed(p,s,h.len());if n==0{assert(rows(m,h,r,n).len()==0);assert(n*fair::power(m,r)==0);return;}let x=(n-1) as nat;let next=h.push(x);let z=fair::power(m,r);
    assert forall|i:int|0<=i<next.len() implies (#[trigger] next[i])<m by{if i<h.len(){assert(next[i]==h[i]);}}
    cylinder(p,m,next,r);partition(p,m,h,r,x);let a=rows(m,h,r,x);let b=tapes(m,next,r);
    assert(a.len()==x*z);assert(b.len()==z);assert(rows(m,h,r,n)==a+b);
    assert(n*z==x*z+z) by(nonlinear_arith) requires n==x+1;
    assert(rows(m,h,r,n).len()==n*z);
    assert forall|j:int|0<=j<b.len() implies
        below(m,h,r+1,#[trigger]b[j]) && prev(b[j])==(hit(p,h,x)||exposed(p,b[j],next.len())) by{
        let t=b[j];assert(below(m,next,r,t));assert(t.take(h.len() as int) =~= h);
        assert(t.take(next.len() as int)[h.len() as int]==next[h.len() as int]);assert(t[h.len() as int]==x);
        if hit(p,h,x){assert(hit(p,t.take(h.len() as int),t[h.len() as int]));assert(prev(t));}
        if prev(t){let i=choose|i:int|h.len()<=i<t.len() && #[trigger] hit(p,t.take(i),t[i]);
            if i>h.len(){assert(exposed(p,t,next.len()));}}
        if exposed(p,t,next.len()){let i=choose|i:int|next.len()<=i<t.len() && #[trigger] hit(p,t.take(i),t[i]);assert(prev(t));}
    }
    assert forall|j:int|0<=j<(a+b).len() implies below(m,h,r+1,#[trigger](a+b)[j]) by{
        if j<a.len(){assert((a+b)[j]==a[j]);}else{assert((a+b)[j]==b[j-a.len()]);}}
    add(a,b,prev);
    if hit(p,h,x){equal_mass(b,prev,|_:Tape|true);all(b);}else{equal_mass(b,prev,|s:Tape|exposed(p,s,next.len()));}
}
pub type Budget=spec_fn(nat)->nat;
pub open spec fn exposure(p:Policy,m:nat,h:Tape)->nat{fair::hits(m,candidates(p,h))}
pub open spec fn capped(p:Policy,m:nat,cap:Budget)->bool{
    forall|h:Tape|valid_prefix(h,m) ==> #[trigger] exposure(p,m,h)<=cap(h.len())
}
pub open spec fn sumcap(cap:Budget,i:nat,q:nat)->nat decreases q,
{if q==0{0}else{cap(i)+sumcap(cap,i+1,(q-1) as nat)}}
pub proof fn union(p:Policy,m:nat,h:Tape,q:nat,cap:Budget)
    requires valid_prefix(h,m),capped(p,m,cap),
    ensures m*exact(p,m,h,q)<=sumcap(cap,h.len(),q)*fair::power(m,q),
    decreases q,0nat,0nat,
{
    if q==0{assert(exact(p,m,h,q)==0);assert(sumcap(cap,h.len(),q)==0);return;}let r=(q-1) as nat;let z=fair::power(m,r);let b=sumcap(cap,h.len()+1,r);let c=cap(h.len());
    bound_rows(p,m,h,r,m,cap);
    assert(exposure(p,m,h)<=c);
    assert(exact(p,m,h,q)==cases(p,m,h,r,m));assert(m*exact(p,m,h,q)<=m*b*z+exposure(p,m,h)*m*z);
    assert(sumcap(cap,h.len(),q)==b+c);assert(fair::power(m,q)==m*z);
    assert(m*b*z+exposure(p,m,h)*m*z<=(b+c)*(m*z)) by(nonlinear_arith) requires exposure(p,m,h)<=c;
}
proof fn bound_rows(p:Policy,m:nat,h:Tape,r:nat,n:nat,cap:Budget)
    requires n<=m,valid_prefix(h,m),capped(p,m,cap),
    ensures m*cases(p,m,h,r,n)<=n*sumcap(cap,h.len()+1,r)*fair::power(m,r)
        +fair::hits(n,candidates(p,h))*m*fair::power(m,r),
    decreases r,1nat,n,
{
    let z=fair::power(m,r);let b=sumcap(cap,h.len()+1,r);let c=candidates(p,h);
    if n==0{assert(fair::hits(n,c)==0);return;}
    let k=(n-1) as nat;let next=h.push(k);
    assert forall|i:int|0<=i<next.len() implies (#[trigger]next[i])<m by{if i<h.len(){assert(h[i]==next[i]);}}
    bound_rows(p,m,h,r,k,cap);union(p,m,next,r,cap);
    let a=cases(p,m,h,r,k);let t=exact(p,m,next,r);let hits=fair::hits(k,c);
    let f=if hit(p,h,k){z}else{t};let d=if hit(p,h,k){1nat}else{0nat};
    assert(fair::hits(n,c)==hits+d);assert(cases(p,m,h,r,n)==a+f);
    assert(m*f<=b*z+d*m*z) by{if hit(p,h,k){}else{}}
    assert(m*(a+f)<=n*b*z+(hits+d)*m*z) by(nonlinear_arith)
        requires m*a<=k*b*z+hits*m*z,m*f<=b*z+d*m*z,n==k+1;
}
pub proof fn published_bound(p:Policy,m:nat,h:Tape)
    ensures exposure(p,m,h)<=candidates(p,h).len(),
{fair::exposure_cardinality(m,candidates(p,h));}
pub open spec fn recorded(p:Policy,s:Tape)->origin::Trial{(p.finish)(s).trial()}
pub open spec fn trials(p:Policy,xs:Seq<Tape>)->Seq<origin::Trial>{xs.map(|_:int,t:Tape|recorded(p,t))}
pub open spec fn bucket<A:Authority,N:Initiator>(p:Policy,xs:Seq<Tape>,k:Cause)->nat{
    mass(xs,|s:Tape|why::<A,N>(p,s)==k)
}
pub open spec fn residual<A:Authority,N:Initiator>(p:Policy,xs:Seq<Tape>)->nat{
    bucket::<A,N>(p,xs,Cause::Caller)+bucket::<A,N>(p,xs,Cause::Unlinked)+bucket::<A,N>(p,xs,Cause::AfterDraw)
}
proof fn split<A:Authority,N:Initiator>(p:Policy,xs:Seq<Tape>,m:nat)
    requires m<=fair::space(),forall|i:int|0<=i<xs.len() ==> valid_prefix(#[trigger]xs[i],m) && recorded(p,xs[i]).well::<A,N>(),
    ensures origin::bin::<A,N>(trials(p,xs),origin::Kind::EarlierChallenge)==residual::<A,N>(p,xs)+bucket::<A,N>(p,xs,Cause::Exposed),
        bucket::<A,N>(p,xs,Cause::Exposed)<=mass(xs,|s:Tape|exposed(p,s,0)),
    decreases xs.len(),
{
    if xs.len()==0{return;}let a=xs.drop_last();let t=xs.last();let l=trials(p,xs);
    assert(l.drop_last() =~= trials(p,a));assert(l.last()==recorded(p,t));
    assert forall|i:int|0<=i<a.len() implies valid_prefix(#[trigger]a[i],m) && recorded(p,a[i]).well::<A,N>() by{assert(a[i]==xs[i]);}
    split::<A,N>(p,a,m);prior::<A,N>(p,t,m);
    match why::<A,N>(p,t){Cause::Other=>{},Cause::Caller=>{},Cause::Unlinked=>{},Cause::AfterDraw=>{},Cause::Exposed=>{}}
}
pub open spec fn other<A:Authority,N:Initiator>(ts:Seq<origin::Trial>)->nat{
    origin::bin::<A,N>(ts,origin::Kind::Uncovered)+origin::bin::<A,N>(ts,origin::Kind::Provisioning)
    +origin::bin::<A,N>(ts,origin::Kind::ReusedKey)+origin::bin::<A,N>(ts,origin::Kind::Game)
    +origin::bin::<A,N>(ts,origin::Kind::Unlinked)
}
pub open spec fn wrong(ts:Seq<origin::Trial>)->nat{
    origin::weight(ts,|t:origin::Trial|exists|i:int|0<=i<t.tape.len() && (#[trigger]t.tape[i]).wrong())
}
pub proof fn application<A:Authority,N:Initiator>(p:Policy,m:nat,q:nat,cap:Budget)
    requires 0<m<=fair::space(),capped(p,m,cap),
        forall|s:Tape|valid_prefix(s,m) && s.len()==q ==> #[trigger] recorded(p,s).well::<A,N>(),
    ensures ({let h=Seq::<nat>::empty();let xs=tapes(m,h,q);let ts=trials(p,xs);let r=residual::<A,N>(p,xs);
        &&& ts.len()==fair::power(m,q)
        &&& origin::bin::<A,N>(ts,origin::Kind::EarlierChallenge)==r+bucket::<A,N>(p,xs,Cause::Exposed)
        &&& bucket::<A,N>(p,xs,Cause::Exposed)<=exact(p,m,h,q)
        &&& exact(p,m,h,q)<=ts.len()
        &&& m*exact(p,m,h,q)<=sumcap(cap,0,q)*fair::power(m,q)
        &&& wrong(ts)<=other::<A,N>(ts)+r+exact(p,m,h,q)
        &&& m*wrong(ts)<=m*(other::<A,N>(ts)+r)+sumcap(cap,0,q)*fair::power(m,q)
        &&& origin::bin::<A,N>(ts,origin::Kind::Game)<=origin::weight(ts,|t:origin::Trial|t.game())
    }),
{
    let h=Seq::<nat>::empty();let xs=tapes(m,h,q);let ts=trials(p,xs);let w=fair::power(m,q);
    cylinder(p,m,h,q);union(p,m,h,q,cap);
    assert forall|i:int|0<=i<xs.len() implies valid_prefix(#[trigger]xs[i],m) && recorded(p,xs[i]).well::<A,N>() by{assert(below(m,h,q,xs[i]));}
    assert forall|i:int|0<=i<ts.len() implies (#[trigger]ts[i]).well::<A,N>() by{assert(ts[i]==recorded(p,xs[i]));}
    origin::counted::<A,N>(ts);split::<A,N>(p,xs,m);
    let f=|s:Tape|exposed(p,s,0);bound_mass(xs,f);
    let d=wrong(ts);let a=other::<A,N>(ts)+residual::<A,N>(p,xs);let e=exact(p,m,h,q);let b=sumcap(cap,0,q);
    assert(m*d<=m*a+b*w) by(nonlinear_arith) requires d<=a+e,m*e<=b*w;
}
proof fn bound_mass(xs:Seq<Tape>,f:spec_fn(Tape)->bool) ensures mass(xs,f)<=xs.len(),decreases xs.len(),
{if xs.len()>0{bound_mass(xs.drop_last(),f);}}
pub proof fn ordered_budget(i:nat,q:nat,external:nat)
    ensures sumcap(|j:nat|j+external,i,q)==q*(i+external)+fair::pairs(q),
    decreases q,
{let cap=|j:nat|j+external;if q==0{assert(sumcap(cap,i,q)==0);assert(fair::pairs(q)==0);}else{
    let r=(q-1) as nat;ordered_budget(i+1,r,external);
    assert(sumcap(cap,i,q)==i+external+sumcap(cap,i+1,r));assert(sumcap(cap,i+1,r)==r*((i+1)+external)+fair::pairs(r));
    assert((i+external)+r*((i+1)+external)+fair::pairs(r)==q*(i+external)+fair::pairs(q)) by(nonlinear_arith)
        requires q==r+1,fair::pairs(q)==fair::pairs(r)+r;}}
pub type Foreign=spec_fn(Tape)->Tape;
pub open spec fn covered(p:Policy,m:nat,foreign:Foreign,limit:nat)->bool{
    forall|h:Tape|valid_prefix(h,m) ==> {
        let f=#[trigger] foreign(h);
        &&& f.len()<=limit
        &&& forall|i:nat|i<m && #[trigger] hit(p,h,i) ==> h.contains(i) || f.contains(i)
    }
}
proof fn cover_count(n:nat,a:Tape,b:Tape)
    requires forall|i:nat|i<n && #[trigger] a.contains(i) ==> b.contains(i),
    ensures fair::hits(n,a)<=fair::hits(n,b),
    decreases n,
{if n>0{let k=(n-1) as nat;cover_count(k,a,b);if a.contains(k){assert(b.contains(k));}}}
pub proof fn coverage_budget(p:Policy,m:nat,foreign:Foreign,limit:nat)
    requires covered(p,m,foreign,limit),
    ensures capped(p,m,|i:nat|i+limit),
{
    assert forall|h:Tape|valid_prefix(h,m) implies #[trigger] exposure(p,m,h)<=h.len()+limit by{
        let f=foreign(h);let a=candidates(p,h);let b=h+f;
        assert forall|i:nat|i<m && #[trigger] a.contains(i) implies b.contains(i) by{
            assert(hit(p,h,i));if h.contains(i){let j=choose|j:int|0<=j<h.len() && h[j]==i;assert(b[j]==i);}
            else{assert(f.contains(i));let j=choose|j:int|0<=j<f.len() && f[j]==i;assert(b[h.len() as int+j]==i);}
        }
        cover_count(m,a,b);fair::exposure_cardinality(m,b);
    }
}
pub proof fn client32<A:Authority,N:Initiator>(p:Policy,q:nat,foreign:Foreign,limit:nat)
    requires covered(p,fair::space(),foreign,limit),
        forall|s:Tape|valid_prefix(s,fair::space()) && s.len()==q ==> #[trigger] recorded(p,s).well::<A,N>(),
    ensures ({let m=fair::space();let h=Seq::<nat>::empty();let xs=tapes(m,h,q);let ts=trials(p,xs);
        &&& m==115792089237316195423570985008687907853269984665640564039457584007913129639936nat
        &&& m*bucket::<A,N>(p,xs,Cause::Exposed)<=(q*limit+fair::pairs(q))*fair::power(m,q)
        &&& 2*fair::pairs(q)==q*(q-1)
        &&& m*wrong(ts)<=m*(other::<A,N>(ts)+residual::<A,N>(p,xs))+(q*limit+fair::pairs(q))*fair::power(m,q)
    }),
{
    let m=fair::space();let h=Seq::<nat>::empty();let xs=tapes(m,h,q);
    fair::challenge_space();fair::pairs_formula(q);coverage_budget(p,m,foreign,limit);ordered_budget(0,q,limit);
    application::<A,N>(p,m,q,|i:nat|i+limit);
    let a=bucket::<A,N>(p,xs,Cause::Exposed);let b=exact(p,m,h,q);let c=(q*limit+fair::pairs(q))*fair::power(m,q);
    assert(m*a<=c) by(nonlinear_arith) requires a<=b,m*b<=c;
}
// Integer-weighted public/auxiliary choices made before the future fair challenge tape.
pub struct Context{pub policy:Policy,pub weight:nat,pub foreign:Foreign,pub limit:nat}
pub struct Accounting{pub total:nat,pub bad:nat,pub residual:nat,pub exact:nat,pub linear:nat}
pub open spec fn mixed<A:Authority,N:Initiator>(cs:Seq<Context>,q:nat)->Accounting decreases cs.len(){
    if cs.len()==0{Accounting{total:0,bad:0,residual:0,exact:0,linear:0}}else{
        let a=mixed::<A,N>(cs.drop_last(),q);let c=cs.last();let p=c.policy;let m=fair::space();let w=c.weight;
        let h=Seq::<nat>::empty();let xs=tapes(m,h,q);let ts=trials(p,xs);
        Accounting{total:a.total+w*ts.len(),bad:a.bad+w*wrong(ts),residual:a.residual+w*(other::<A,N>(ts)+residual::<A,N>(p,xs)),
            exact:a.exact+w*exact(p,m,h,q),linear:a.linear+w*((q*c.limit+fair::pairs(q))*fair::power(m,q))}
    }
}
pub open spec fn admitted<A:Authority,N:Initiator>(c:Context,q:nat)->bool{
    covered(c.policy,fair::space(),c.foreign,c.limit) && forall|s:Tape|valid_prefix(s,fair::space()) && s.len()==q
        ==> #[trigger] recorded(c.policy,s).well::<A,N>()
}
pub proof fn mixture<A:Authority,N:Initiator>(cs:Seq<Context>,q:nat)
    requires forall|i:int|0<=i<cs.len() ==> #[trigger] admitted::<A,N>(cs[i],q),
    ensures ({let a=mixed::<A,N>(cs,q);a.bad<=a.residual+a.exact && a.exact<=a.total
        && fair::space()*a.exact<=a.linear && fair::space()*a.bad<=fair::space()*a.residual+a.linear}),
    decreases cs.len(),
{
    if cs.len()==0{return;}
    let b=cs.drop_last();let c=cs.last();let p=c.policy;let m=fair::space();let w=c.weight;
    assert forall|i:int|0<=i<b.len() implies #[trigger] admitted::<A,N>(b[i],q) by{assert(b[i]==cs[i]);}
    mixture::<A,N>(b,q);assert(admitted::<A,N>(c,q));
    coverage_budget(p,m,c.foreign,c.limit);ordered_budget(0,q,c.limit);fair::challenge_space();
    application::<A,N>(p,m,q,|i:nat|i+c.limit);
    let h=Seq::<nat>::empty();let xs=tapes(m,h,q);let ts=trials(p,xs);
    let a=mixed::<A,N>(b,q);let z=exact(p,m,h,q);let t=ts.len();let d=wrong(ts);
    let u=other::<A,N>(ts)+residual::<A,N>(p,xs);let l=(q*c.limit+fair::pairs(q))*fair::power(m,q);
    assert(a.bad+w*d<=a.residual+w*u+(a.exact+w*z)) by(nonlinear_arith)
        requires a.bad<=a.residual+a.exact,d<=u+z;
    assert(a.exact+w*z<=a.total+w*t) by(nonlinear_arith) requires a.exact<=a.total,z<=t;
    assert(m*(a.exact+w*z)<=a.linear+w*l) by(nonlinear_arith) requires m*a.exact<=a.linear,m*z<=l;
    assert(m*(a.bad+w*d)<=m*(a.residual+w*u)+a.linear+w*l) by(nonlinear_arith)
        requires m*a.bad<=m*a.residual+a.linear,m*d<=m*u+l;
}
}
}
