pub mod prefixes {
use super::*;
use super::uniform::checked;
#[cfg(verus_keep_ghost)]
use super::uniform::{safe,all,cuts};
use vstd::prelude::*;
verus! {
pub type Plan<L> = spec_fn(L,u64)->Option<(Command,Data)>;
pub type React<L> = spec_fn(L,u64,Command,Action,Option<Bytes>)->L;
pub type Tape=Seq<(u64,u64)>;
pub struct Row {pub command:Command,pub action:Action,pub wire:Option<Wire>,pub answer:Option<Bytes>}
pub struct Run<L,G> {pub local:L,pub scheduler:Snapshot,pub challenger:G,pub rows:Seq<Row>,pub cut:Option<Wire>}
pub open spec fn finish<L,G>(l:L,s:Snapshot,g:G,cut:Option<Wire>)->Run<L,G> {
    Run{local:l,scheduler:s,challenger:g,rows:Seq::empty(),cut}
}
pub open spec fn prepend<L,G>(row:Row,rest:Run<L,G>)->Run<L,G> {
    Run{rows:seq![row]+rest.rows,..rest}
}
// A caller sees its own words and genuine public answers. The separate challenger
// state/coin is used only by the existing packet oracle. Both programs use the
// same scheduler, oracle, policy and tape on this comparison within one arm.
pub open spec fn walk<L,G>(pick:Plan<L>,post:React<L>,game:PacketOracle<G,u64>,
    l:L,s:Snapshot,g:G,words:Tape,guard:bool)->Run<L,G> decreases words.len() {
    if words.len()==0 || pick(l,words[0].0).is_none() {finish(l,s,g,None)} else {
        let (cmd,data)=pick(l,words[0].0).unwrap();let (ns,a)=s.eval(cmd);let w=wire(a,data);
        if guard && cuts(s,cmd,data) {finish(l,s,g,w)} else {
            let (ng,ans)=lift(game)(g,w,words[0].1);
            let nl=post(l,words[0].0,cmd,a,ans);
            prepend(Row{command:cmd,action:a,wire:w,answer:ans},walk(pick,post,game,nl,ns,ng,words.skip(1),guard))
        }
    }
}
pub open spec fn ok(row:Row)->bool {row.wire matches Some(w) ==> safe(w)}
// On any complete execution the cut is the *first* original unsafe wire.
// The recorded prefix includes silent answers, ineligible asks and feedback.
pub proof fn first<L,G>(pick:Plan<L>,post:React<L>,game:PacketOracle<G,u64>,
    l:L,s:Snapshot,g:G,words:Tape)
    ensures ({
        let raw=walk(pick,post,game,l,s,g,words,false);let kept=walk(pick,post,game,l,s,g,words,true);
        let k=kept.rows.len();
        &&& k<=raw.rows.len()<=words.len()
        &&& raw.rows.take(k as int)==kept.rows
        &&& forall|i:int| 0<=i<k ==> #[trigger] ok(kept.rows[i])
        &&& match kept.cut {
            None=>raw==kept,
            Some(w)=>k<raw.rows.len() && raw.rows[k as int].wire==Some(w) && !safe(w),
        }
    }),decreases words.len() {
    if words.len()>0 && pick(l,words[0].0).is_some() {
        let (c,b)=pick(l,words[0].0).unwrap();let (ns,a)=s.eval(c);let w=wire(a,b);
        let (ng,y)=lift(game)(g,w,words[0].1);let nl=post(l,words[0].0,c,a,y);
        let tail=words.skip(1);first(pick,post,game,nl,ns,ng,tail);
        let raw=walk(pick,post,game,l,s,g,words,false);
        let kept=walk(pick,post,game,l,s,g,words,true);
        if !cuts(s,c,b) {
            let z=walk(pick,post,game,nl,ns,ng,tail,true);let r=walk(pick,post,game,nl,ns,ng,tail,false);
            assert(raw.rows.take(kept.rows.len() as int)=~=kept.rows) by {
                assert forall|i:int| 0<=i<kept.rows.len() implies #[trigger] raw.rows[i]==kept.rows[i] by {
                    if i>0 {assert(r.rows[i-1]==r.rows.take(z.rows.len() as int)[i-1]);}
                }
            }
            assert forall|i:int| 0<=i<kept.rows.len() implies #[trigger] ok(kept.rows[i]) by {
                if i>0 {assert(kept.rows[i]==z.rows[i-1]);}
            }
            if kept.cut.is_some() {assert(raw.rows[kept.rows.len() as int]==r.rows[z.rows.len() as int]);}
        } else {assert(raw.rows.take(0)=~=Seq::<Row>::empty());}
    } else {assert(Seq::<Row>::empty().take(0)=~=Seq::<Row>::empty());}
}
pub trait Caller {
    type Local;
    spec fn local(&self)->Self::Local;
    spec fn plan()->Plan<Self::Local>;
    spec fn react()->React<Self::Local>;
    fn choose(&self,word:u64)->(x:Option<(Command,Buffers)>)
        ensures match x {
            Some((cmd,b))=>Self::plan()(self.local(),word)==Some((cmd,b.data())),
            None=>Self::plan()(self.local(),word).is_none(),
        };
    fn observe(&mut self,word:u64,cmd:Command,action:Action,answer:Option<Vec<u8>>)
        ensures final(self).local()==Self::react()(old(self).local(),word,cmd,action,bytes(answer));
}
// No transcript is allocated by the wrapper. The mathematical rows are ghost.
pub fn execute<C:Caller,P:PacketPort>(caller:&mut C,driver:&mut Driver,queue:&mut PublicQueue,port:&mut P,
    words:&[(u64,u64)])->(out:(usize,bool))
    requires old(driver).valid(),
    ensures ({
        let r=walk(C::plan(),C::react(),P::game(),old(caller).local(),old(driver).snapshot(),old(port).state(),words@,true);
        &&& (out.0 as nat,out.1)==(r.rows.len(),r.cut.is_some())
        &&& (final(caller).local(),final(driver).snapshot(),final(port).state())==(r.local,r.scheduler,r.challenger)
        &&& final(driver).valid()
        &&& old(driver).snapshot().accounts(old(queue).calls@) ==> final(driver).snapshot().accounts(final(queue).calls@)
        &&& all(old(port).invocations()) ==> all(final(port).invocations())
    }) {
    let ghost target=walk(C::plan(),C::react(),P::game(),caller.local(),driver.snapshot(),port.state(),words@,true);
    assert(words@.skip(0)=~=words@);
    let mut i:usize=0;let mut stopped=false;
    while i<words.len()
        invariant i<=words.len(),!stopped,driver.valid(),
            target==walk(C::plan(),C::react(),P::game(),old(caller).local(),old(driver).snapshot(),old(port).state(),words@,true),
            old(driver).snapshot().accounts(old(queue).calls@) ==> driver.snapshot().accounts(queue.calls@),
            all(old(port).invocations()) ==> all(port.invocations()),
            ({
                let tail=walk(C::plan(),C::react(),P::game(),caller.local(),driver.snapshot(),port.state(),words@.skip(i as int),true);
                (target.local,target.scheduler,target.challenger,target.cut)==(tail.local,tail.scheduler,tail.challenger,tail.cut)
                    && target.rows.len()==i+tail.rows.len()
            }),
        decreases words.len()-i,
    {
        let ghost l=caller.local();let ghost s=driver.snapshot();let ghost g=port.state();
        let ghost ts=words@.skip(i as int);
        let (word,coin)=words[i];
        assert(ts.len()>0 && ts[0]==(word,coin));
        let ghost tail=walk(C::plan(),C::react(),P::game(),l,s,g,ts,true);
        let (cmd,b)=match caller.choose(word) {Some(x)=>x,None=>{assert(tail==finish(l,s,g,None));return (i,false)}};
        let (a,ans)=match checked(&mut stopped,driver,queue,port,cmd,b,coin) {
            Some(x)=>x,None=>{
                let ghost w=wire(s.eval(cmd).1,b.data());assert(w.is_some());
                assert(tail==finish(l,s,g,w));
                return (i,true)
            }
        };
        caller.observe(word,cmd,a,ans);
        assert(ts.skip(1)=~=words@.skip(i as int+1));
        i+=1;
    }
    (i,false)
}
pub type Vote<L,G> = spec_fn(Run<L,G>)->bool;
pub struct Ticket<L,G> {pub local:L,pub s:Snapshot,pub g:G,pub words:Tape,pub weight:nat}
pub type Population<L,G>=Seq<Ticket<L,G>>;
pub enum Count {Raw,Guarded,Cut}
pub open spec fn mass<L,G>(pop:Population<L,G>,pick:Plan<L>,post:React<L>,game:PacketOracle<G,u64>,vote:Vote<L,G>,mode:Count)
    ->nat decreases pop.len() {
    if pop.len()==0 {0} else {
        let t=pop[0];let r=walk(pick,post,game,t.local,t.s,t.g,t.words,mode!=Count::Raw);
        (if match mode {Count::Cut=>r.cut.is_some(),_=>vote(r)} {t.weight}else{0})
            +mass(pop.skip(1),pick,post,game,vote,mode)
    }
}
// Exact, original finite weights. A policy stopped by the guard contributes one
// ticket weight regardless of the number of out-of-range calls in its suffix.
pub proof fn transfer<L,G>(pop:Population<L,G>,pick:Plan<L>,post:React<L>,game:PacketOracle<G,u64>,vote:Vote<L,G>)
    ensures ({
        let a=mass(pop,pick,post,game,vote,Count::Raw);let b=mass(pop,pick,post,game,vote,Count::Guarded);
        let cut=mass(pop,pick,post,game,vote,Count::Cut);a<=b+cut && b<=a+cut
    }),decreases pop.len() {
    if pop.len()>0 {
        let t=pop[0];first(pick,post,game,t.local,t.s,t.g,t.words);
        transfer(pop.skip(1),pick,post,game,vote);
    }
}
pub open spec fn total<L,G>(pop:Population<L,G>)->nat decreases pop.len() {
    if pop.len()==0 {0} else {pop[0].weight+total(pop.skip(1))}
}
pub open spec fn public_vote<L,G>(output:spec_fn(L,bool)->bool)->Vote<L,G> {
    |r:Run<L,G>|output(r.local,r.cut.is_some())
}
pub open spec fn delta(a:nat,b:nat)->nat {if a>b {(a-b) as nat}else{(b-a) as nat}}
pub struct Counts {pub r:nat,pub g:nat,pub bad:nat,pub total:nat}
pub open spec fn counts<L,G>(pop:Population<L,G>,pick:Plan<L>,post:React<L>,game:PacketOracle<G,u64>,
    output:spec_fn(L,bool)->bool)->Counts {
    let obs=public_vote(output);
    Counts{r:mass(pop,pick,post,game,obs,Count::Raw),g:mass(pop,pick,post,game,obs,Count::Guarded),
        bad:mass(pop,pick,post,game,obs,Count::Cut),total:total(pop)}
}
proof fn scale(x:nat,y:nat,b:nat,w:nat)
    requires x<=y+b && y<=x+b,
    ensures x*w<=y*w+b*w && y*w<=x*w+b*w {
    assert(x*w<=y*w+b*w && y*w<=x*w+b*w) by(nonlinear_arith) requires x<=y+b,y<=x+b;
}
// Uses the identical public caller, published vote and guard in both arms.
// Guarded middle advantage remains the advantage of that one feasible program.
pub proof fn paired<L,A,B>(left:Population<L,A>,right:Population<L,B>,pick:Plan<L>,post:React<L>,
    ga:PacketOracle<A,u64>,gb:PacketOracle<B,u64>,output:spec_fn(L,bool)->bool)
    ensures ({
        let a=counts(left,pick,post,ga,output);let b=counts(right,pick,post,gb,output);
        delta(a.r*b.total,b.r*a.total)<=delta(a.g*b.total,b.g*a.total)+a.bad*b.total+b.bad*a.total
    }) {
    transfer(left,pick,post,ga,public_vote(output));transfer(right,pick,post,gb,public_vote(output));
    let a=counts(left,pick,post,ga,output);let b=counts(right,pick,post,gb,output);
    scale(a.r,a.g,a.bad,b.total);scale(b.r,b.g,b.bad,a.total);
}

}
}
