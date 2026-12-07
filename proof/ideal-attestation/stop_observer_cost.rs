// Runtime adapter for the typed Matches observer on a bounded public archive.
pub mod stop_cost {
use super::*;
use stopped_public_observer::{self as stop,Item,Selection,Transfer,Matches,PublicRule};
use vstd::slice::slice_subrange;
verus! {
pub type Token=Item<Transfer>;
pub open spec fn rule()->stop::Rule<Selection,Transfer>{|s:Selection,h:Seq<Token>|Matches.test(s,h)}
pub open spec fn tri(n:nat)->nat decreases n{if n==0{0}else{tri((n-1) as nat)+n}}
pub proof fn triangle(n:nat) ensures 2*tri(n)==n*(n+1),decreases n,{
    if n>0{let k=(n-1) as nat;triangle(k);assert(tri(n)==tri(k)+n);
        assert(2*(tri(k)+n)==n*(n+1)) by(nonlinear_arith) requires n==k+1,2*tri(k)==k*(k+1);assert(2*tri(n)==2*(tri(k)+n));}else{assert(n==0 && tri(n)==0);}
}
pub proof fn monotone(n:nat,m:nat) requires n<=m,ensures tri(n)<=tri(m),{
    triangle(n);triangle(m);
    assert(n*(n+1)<=m*(m+1)) by(nonlinear_arith) requires 0<=n<=m;
}
pub open spec fn fits(n:nat)->bool {n<=usize::MAX && n+1<=u64::MAX && tri(n)<=u64::MAX}
pub proof fn limit(n:nat) ensures fits(n)==(n<=usize::MAX && n<=6074000999),{
    triangle(6074000999);triangle(6074001000);
    assert(tri(6074000999)==18446744070963499500nat && tri(6074001000)==18446744077037500500nat);
    if n<=6074000999{monotone(n,6074000999);}else{monotone(6074001000,n);}
}
pub open spec fn reads(s:Selection,h:Seq<Token>)->nat decreases h.len(){
    if h.len()==0{0}else{reads(s,h.drop_last())+if s.first.is_some() && h.last().token.bytes.len()>0{1nat}else{0nat}}
}
pub open spec fn all_reads(s:Selection,h:Seq<Token>)->nat decreases h.len(){
    if h.len()==0{0}else{all_reads(s,h.drop_last())+reads(s,h)}
}
pub struct Program{pub selection:Selection,pub flip:bool}
pub struct Work{pub compile:u64,pub checks:u64,pub views:u64,pub visits:u64,pub bytes:u64,pub arrivals:u64,pub votes:u64}
pub struct Answer{pub n:usize,pub rule:bool,pub terminal:bool,pub bit:bool,pub work:Work}
pub fn compile(kind:u8,phase:u8,destination:u8,occurrence:usize,first:Option<u8>,flip:bool)->(r:(Program,Work))
    ensures r.0.selection==(Selection{kind,phase,destination,occurrence,first}),r.0.flip==flip,
        r.1==(Work{compile:1,checks:0,views:0,visits:0,bytes:0,arrivals:0,votes:0}),
{
    (Program{selection:Selection{kind,phase,destination,occurrence,first},flip},
     Work{compile:1,checks:0,views:0,visits:0,bytes:0,arrivals:0,votes:0})
}
// Uses the same eager first-byte test as Matches::decide, before its metadata tests.
fn scan(s:&Selection,h:&[Token])->(r:(bool,u64,u64))
    requires h.len()<=6074000999,
    ensures r.0==rule()(*s,h@),r.1==h.len(),r.2==reads(*s,h@),r.2<=r.1,
{
    let mut found:usize=0;let mut visits=0u64;let mut bytes=0u64;
    for i in 0..h.len() invariant found<=i,visits==i,bytes<=visits,
        found==stop::count(*s,h@.take(i as int)),bytes==reads(*s,h@.take(i as int)),
    {
        let t=&h[i].token;visits+=1;
        let starts=match s.first{None=>true,Some(b)=>if t.bytes.len()>0{bytes+=1;t.bytes[0]==b}else{false}};
        if t.kind==s.kind && t.phase==s.phase && t.destination==s.destination && starts{found+=1;}
        proof{let next=h@.take(i+1);assert(next.drop_last() =~= h@.take(i as int));assert(next.last()==h@[i as int]);}
    }
    assert(h@.take(h.len() as int) =~= h@);(found>=s.occurrence,visits,bytes)
}
pub open spec fn exact(s:Selection,c:stop::Cut<Transfer>,w:Work)->bool{
    &&& w.compile==1 && w.votes==1 && w.arrivals==c.seen.len()
    &&& w.checks==1+c.seen.len() && w.views==w.checks
    &&& w.visits==tri(c.seen.len()) && w.bytes==all_reads(s,c.seen) && w.bytes<=w.visits
    &&& s.first.is_none() ==> w.bytes==0
}
pub fn lifted(xs:&[Token],kind:u8,phase:u8,destination:u8,occurrence:usize,first:Option<u8>,flip:bool)->(out:Answer)
    requires fits(xs.len() as nat),
    ensures ({let s=Selection{kind,phase,destination,occurrence,first};let c=stop::cut(s,rule(),xs@);
        &&& out.n==c.seen.len() && out.rule==c.by_rule && out.terminal==c.terminal
        &&& out.bit==(flip!=c.by_rule) && exact(s,c,out.work)}),
{
    proof{limit(xs.len() as nat);}
    let (p,mut w)=compile(kind,phase,destination,occurrence,first,flip);let mut n=0usize;
    let empty=slice_subrange(xs,0,0);assert(empty@ =~= Seq::empty());assert(xs@.take(0) =~= Seq::empty());
    let (mut by_rule,v,b)=scan(&p.selection,empty);let mut terminal=false;
    w.views+=1;w.checks+=1;w.visits+=v;w.bytes+=b;
    while !by_rule && !terminal && n<xs.len()
        invariant xs.len()<=6074000999,n<=xs.len(),w.compile==1,w.votes==0,w.arrivals==n,w.views==1+n,w.checks==1+n,
            w.visits==tri(n as nat),w.bytes<=w.visits,w.bytes==all_reads(p.selection,xs@.take(n as int)),
            p.selection.first.is_none() ==> w.bytes==0,
            stop::cut(p.selection,rule(),xs@.take(n as int))==(stop::Cut{seen:xs@.take(n as int),by_rule,terminal}),
        decreases xs.len()-n,
    {
        let ghost prior=xs@.take(n as int);let ghost old=stop::cut(p.selection,rule(),prior);
        assert(old.seen==prior && !old.done());
        terminal=xs[n].terminal;w.arrivals+=1;n+=1;
        let h=slice_subrange(xs,0,n);w.views+=1;
        let (pass,v,b)=scan(&p.selection,h);w.checks+=1;
        proof{
            let next=xs@.take(n as int);assert(h@ =~= next);assert(next.drop_last() =~= xs@.take(n-1));
            assert(next.last()==xs@[n-1]);assert(old.seen.push(next.last()) =~= next);
            assert(stop::cut(p.selection,rule(),next)==stop::step(p.selection,rule(),old,next.last()));
            assert(stop::cut(p.selection,rule(),next)==(stop::Cut{seen:next,by_rule:pass,terminal}));
            limit(n as nat);
            if p.selection.first.is_none(){no_reads(p.selection,next);}
        }
        w.visits+=v;w.bytes+=b;by_rule=pass;
    }
    proof{
        let h=xs@.take(n as int);stop::prefix(p.selection,rule(),xs@,n as int);
        if n==xs.len(){assert(h =~= xs@);}
    }
    w.votes+=1;
    Answer{n,rule:by_rule,terminal,bit:p.flip!=by_rule,work:w}
}
pub proof fn no_reads(s:Selection,h:Seq<Token>) requires s.first.is_none(), ensures reads(s,h)==0,decreases h.len(),{
    if h.len()>0{no_reads(s,h.drop_last());}
}
// Charge classes: build, predicate dispatch, borrowed prefix view, visited record,
// payload byte inspection, new-token/loop step, final public vote.
pub open spec fn counts(w:Work)->Seq<nat>{
    seq![w.compile as nat,w.checks as nat,w.views as nat,w.visits as nat,w.bytes as nat,w.arrivals as nat,w.votes as nat]
}
pub open spec fn caps(s:Selection,n:nat)->Seq<nat>{
    seq![1nat,1+n,1+n,tri(n),if s.first.is_some(){tri(n)}else{0nat},n,1nat]
}
pub proof fn bounded(s:Selection,c:stop::Cut<Transfer>,w:Work,n:nat)
    requires c.seen.len()<=n,exact(s,c,w),
    ensures forall|i:int|0<=i<7 ==> #[trigger]counts(w)[i]<=#[trigger]caps(s,n)[i],
{
    monotone(c.seen.len(),n);
    assert forall|i:int|0<=i<7 implies #[trigger]counts(w)[i]<=#[trigger]caps(s,n)[i] by{
        if i==0{}else if i==1{}else if i==2{}else if i==3{}else if i==4{}else if i==5{}else{}
    }
}
pub open spec fn bill(s:Selection,w:Work,n:nat,prices:Seq<(real,pricing::Range)>)->Seq<pricing::Charge>{
    prices.map(|i:int,p:(real,pricing::Range)|pricing::Charge{
        actual_count:counts(w)[i] as int,cap:caps(s,n)[i] as int,actual_cost:p.0,range:p.1})
}
pub proof fn runtime(s:Selection,c:stop::Cut<Transfer>,w:Work,n:nat,prices:Seq<(real,pricing::Range)>,
    remainder:real,remainder_cap:real,total_cap:real)
    requires exact(s,c,w),c.seen.len()<=n,prices.len()==7,
        forall|i:int|0<=i<7 ==> pricing::inside((#[trigger]prices[i]).1,prices[i].0),
        0real<=remainder<=remainder_cap,
        remainder_cap+pricing::allowance(bill(s,w,n,prices))<=total_cap,
    ensures remainder+pricing::actual(bill(s,w,n,prices))<=total_cap,
{
    bounded(s,c,w,n);let charges=bill(s,w,n,prices);
    assert forall|i:int|0<=i<charges.len() implies ({
        let ch=#[trigger]charges[i];ch.actual_count<=ch.cap && pricing::inside(ch.range,ch.actual_cost)
    }) by{assert(pricing::inside(prices[i].1,prices[i].0));assert(counts(w)[i]<=caps(s,n)[i]);}
    pricing::runtime(charges);
}
}
}
