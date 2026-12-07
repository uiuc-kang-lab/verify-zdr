// Incremental implementation of the public Matches rule, with the same typed cut.
pub mod incremental_stop {
use super::*;
use stopped_public_observer::{self as stop,Cut,Selection,Transfer};
use stop_cost::{self as rescan,Answer,Program,Token,Work};
verus! {
pub open spec fn fits(n:nat)->bool {n<=usize::MAX && n+1<=u64::MAX}
pub open spec fn caps(probe:bool,n:nat)->Seq<nat>{
    seq![1nat,n+1,0nat,n,if probe{n}else{0nat},n,1nat]
}
pub open spec fn exact(s:Selection,c:Cut<Transfer>,w:Work)->bool{
    &&& w.compile==1 && w.votes==1 && w.arrivals==c.seen.len()
    &&& w.checks==1+c.seen.len() && w.views==0 && w.visits==c.seen.len()
    &&& w.bytes==rescan::reads(s,c.seen) && w.bytes<=w.visits
    &&& s.first.is_none() ==> w.bytes==0
}
pub struct Monitor {
    program:Program, work:Work, n:usize, hits:usize, passed:bool, ended:bool,
    history:Ghost<Seq<Token>>,
}
impl Monitor {
    pub closed spec fn selection(&self)->Selection{self.program.selection}
    pub closed spec fn flip(&self)->bool{self.program.flip}
    pub closed spec fn view(&self)->Cut<Transfer>{
        Cut{seen:self.history@,by_rule:self.passed,terminal:self.ended}
    }
    pub closed spec fn valid(&self)->bool{
        let h=self.history@;let s=self.selection();let w=self.work;
        &&& fits(h.len()) && h.len()==self.n && self.hits<=self.n
        &&& self.hits==stop::count(s,h) && self.passed==(self.hits>=s.occurrence)
        &&& self.ended==(h.len()>0 && h.last().terminal)
        &&& w.compile==1 && w.votes==0 && w.arrivals==h.len() && w.checks==1+h.len()
        &&& w.views==0 && w.visits==h.len() && w.bytes==rescan::reads(s,h) && w.bytes<=w.visits
        &&& s.first.is_none() ==> w.bytes==0
    }
    pub fn new(kind:u8,phase:u8,destination:u8,occurrence:usize,first:Option<u8>,flip:bool)->(a:Self)
        ensures a.valid(),a.flip()==flip,a.selection()==(Selection{kind,phase,destination,occurrence,first}),
            a.view()==stop::cut(a.selection(),rescan::rule(),Seq::empty()),
    {
        let (program,mut work)=rescan::compile(kind,phase,destination,occurrence,first,flip);
        let passed=program.selection.occurrence==0;
        work.checks+=1;
        Monitor{program,work,n:0,hits:0,passed,ended:false,history:Ghost(Seq::empty())}
    }
    pub fn done(&self)->(d:bool) ensures d==self.view().done(),{self.passed || self.ended}
    pub fn observe(&mut self,t:&Token)
        requires old(self).valid(),!old(self).view().done(),fits(old(self).view().seen.len()+1),
        ensures final(self).valid(),final(self).selection()==old(self).selection(),final(self).flip()==old(self).flip(),
            final(self).view()==stop::step(old(self).selection(),rescan::rule(),old(self).view(),*t),
    {
        let ghost before=self.history@;
        let s=&self.program.selection;let item=&t.token;
        self.work.arrivals+=1;
        self.work.visits+=1;
        let starts=match s.first {
            None=>true,
            Some(b)=>if item.bytes.len()>0 {self.work.bytes+=1;item.bytes[0]==b}else{false}
        };
        if item.kind==s.kind && item.phase==s.phase && item.destination==s.destination && starts{self.hits+=1;}
        self.n+=1;
        self.ended=t.terminal;
        self.passed=self.hits>=s.occurrence;
        self.work.checks+=1;
        self.history=Ghost(before.push(*t));
        assert(self.history@.drop_last() =~= before);
    }
    pub fn finish(self)->(out:Answer)
        requires self.valid(),
        ensures ({let c=self.view();out.n==c.seen.len() && out.rule==c.by_rule && out.terminal==c.terminal
            && out.bit==(self.flip()!=c.by_rule) && exact(self.selection(),c,out.work)}),
    {
        let mut w=self.work;w.votes+=1;
        Answer{n:self.n,rule:self.passed,terminal:self.ended,bit:self.program.flip!=self.passed,work:w}
    }
}
pub fn lifted(xs:&[Token],kind:u8,phase:u8,destination:u8,occurrence:usize,first:Option<u8>,flip:bool)->(out:Answer)
    requires fits(xs.len() as nat),
    ensures ({let s=Selection{kind,phase,destination,occurrence,first};let c=stop::cut(s,rescan::rule(),xs@);
        &&& out.n==c.seen.len() && out.rule==c.by_rule && out.terminal==c.terminal
        &&& out.bit==(flip!=c.by_rule) && exact(s,c,out.work)}),
{
    let mut m=Monitor::new(kind,phase,destination,occurrence,first,flip);
    let ghost s=m.selection();let mut i=0usize;
    assert(xs@.take(0) =~= Seq::empty());
    while !m.done() && i<xs.len()
        invariant fits(xs.len() as nat),i<=xs.len(),m.valid(),m.selection()==s,m.flip()==flip,
            m.view()==stop::cut(s,rescan::rule(),xs@.take(i as int)),m.view().seen==xs@.take(i as int),
        decreases xs.len()-i,
    {
        let ghost old=m.view();
        m.observe(&xs[i]);i+=1;
        proof{
            let h=xs@.take(i as int);assert(h.drop_last() =~= xs@.take(i-1));assert(h.last()==xs@[i-1]);
            assert(old.seen.push(h.last()) =~= h);assert(m.view()==stop::cut(s,rescan::rule(),h));
        }
    }
    proof{
        stop::prefix(s,rescan::rule(),xs@,i as int);
        if i==xs.len(){assert(xs@.take(i as int) =~= xs@);}
    }
    m.finish()
}
// Compare the executable programs on the intersection of their representable domains.
pub proof fn previous_visits(n:nat) ensures n<=rescan::tri(n),decreases n,{
    if n>0{previous_visits((n-1) as nat);}
}
pub fn compare(xs:&[Token],kind:u8,phase:u8,destination:u8,occurrence:usize,first:Option<u8>,flip:bool)
    ->(pair:(Answer,Answer))
    requires rescan::fits(xs.len() as nat),
    ensures ({let (a,b)=pair;
        &&& a.n==b.n && a.rule==b.rule && a.terminal==b.terminal && a.bit==b.bit
        &&& forall|j:int|0<=j<7 ==> #[trigger] rescan::counts(a.work)[j]<=#[trigger] rescan::counts(b.work)[j]
    }),
{
    let a=lifted(xs,kind,phase,destination,occurrence,first,flip);
    let b=rescan::lifted(xs,kind,phase,destination,occurrence,first,flip);
    proof{
        let s=Selection{kind,phase,destination,occurrence,first};let c=stop::cut(s,rescan::rule(),xs@);
        previous_visits(c.seen.len());
        assert(rescan::reads(s,c.seen)<=rescan::all_reads(s,c.seen));
        assert forall|j:int|0<=j<7 implies #[trigger]rescan::counts(a.work)[j]<=#[trigger]rescan::counts(b.work)[j] by{
            if j==0{}else if j==1{}else if j==2{}else if j==3{}else if j==4{}else if j==5{}else{}
        }
    }
    (a,b)
}
pub open spec fn bill(probe:bool,w:Work,n:nat,prices:Seq<(real,pricing::Range)>)->Seq<pricing::Charge>{
    prices.map(|i:int,p:(real,pricing::Range)|pricing::Charge{
        actual_count:rescan::counts(w)[i] as int,cap:caps(probe,n)[i] as int,actual_cost:p.0,range:p.1})
}
pub proof fn bounded(s:Selection,c:Cut<Transfer>,w:Work,n:nat,probe:bool)
    requires exact(s,c,w),c.seen.len()<=n,s.first.is_some() ==> probe,
    ensures forall|i:int|0<=i<7 ==> #[trigger]rescan::counts(w)[i]<=#[trigger]caps(probe,n)[i],
{
    assert forall|i:int|0<=i<7 implies #[trigger]rescan::counts(w)[i]<=#[trigger]caps(probe,n)[i] by{
        if i==0{}else if i==1{}else if i==2{}else if i==3{}else if i==4{}else if i==5{}else{}
    }
}
pub proof fn runtime(s:Selection,c:Cut<Transfer>,w:Work,n:nat,probe:bool,prices:Seq<(real,pricing::Range)>,
    remainder:real,remainder_cap:real,total_cap:real)
    requires exact(s,c,w),c.seen.len()<=n,s.first.is_some() ==> probe,prices.len()==7,
        forall|i:int|0<=i<7 ==> pricing::inside((#[trigger]prices[i]).1,prices[i].0),
        0real<=remainder<=remainder_cap,remainder_cap+pricing::allowance(bill(probe,w,n,prices))<=total_cap,
    ensures remainder+pricing::actual(bill(probe,w,n,prices))<=total_cap,
{
    bounded(s,c,w,n,probe);let charges=bill(probe,w,n,prices);
    assert forall|i:int|0<=i<charges.len() implies ({
        let ch=#[trigger]charges[i];ch.actual_count<=ch.cap && pricing::inside(ch.range,ch.actual_cost)
    }) by{assert(pricing::inside(prices[i].1,prices[i].0));assert(rescan::counts(w)[i]<=caps(probe,n)[i]);}
    pricing::runtime(charges);
}
}
}
