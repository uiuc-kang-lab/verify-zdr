//! Public frame observer with a stop decision before each one-byte read.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::{offer,packet_game};
verus! {
pub type Rule=spec_fn(Seq<u8>)->bool;
pub trait Stop {
    spec fn rule(&self)->Rule;
    fn stop(&self,seen:&[u8])->(yes:bool) ensures yes==self.rule()(seen@);
}

// First accepted stopping prefix, or the entire public observation budget.
pub open spec fn cut(rule:Rule,frame:Seq<u8>,budget:nat)->nat decreases budget {
    if budget==0 {0} else {
        let prior=cut(rule,frame,(budget-1) as nat);
        if prior<budget-1 || rule(frame.take(prior as int)) {prior}else{budget}
    }
}
pub proof fn bounded(rule:Rule,frame:Seq<u8>,budget:nat)
    ensures cut(rule,frame,budget)<=budget,
    decreases budget,
{if budget>0 {bounded(rule,frame,(budget-1) as nat);}}

pub proof fn saturated(rule:Rule,frame:Seq<u8>,k:nat,limit:nat)
    requires k<=limit,cut(rule,frame,k)==k,rule(frame.take(k as int)),
    ensures cut(rule,frame,limit)==k,
    decreases limit-k,
{if limit>k {saturated(rule,frame,k,(limit-1) as nat);}}

// Equal observed bytes give the same decisions up to that boundary.
pub proof fn common(rule:Rule,left:Seq<u8>,right:Seq<u8>,n:nat)
    requires n<=left.len(),n<=right.len(),left.take(n as int)==right.take(n as int),
    ensures cut(rule,left,n)==cut(rule,right,n)
        && rule(left.take(n as int))==rule(right.take(n as int)),
    decreases n,
{
    if n>0 {
        assert(left.take(n as int-1) =~= left.take(n as int).take(n as int-1));
        assert(right.take(n as int-1) =~= right.take(n as int).take(n as int-1));
        common(rule,left,right,(n-1) as nat);
        let i=cut(rule,left,(n-1) as nat);
        bounded(rule,left,(n-1) as nat);
        assert(left.take(i as int) =~= left.take(n as int).take(i as int));
        assert(right.take(i as int) =~= right.take(n as int).take(i as int));
    }
}

pub proof fn stop_cause(rule:Rule,frame:Seq<u8>,limit:nat)
    ensures ({
        let k=cut(rule,frame,limit);
        &&& k<=limit && cut(rule,frame,k)==k
        &&& k<limit ==> rule(frame.take(k as int))
    }),decreases limit,
{if limit>0 {stop_cause(rule,frame,(limit-1) as nat);}}

pub proof fn unchanged_suffix(rule:Rule,left:Seq<u8>,right:Seq<u8>,limit:nat)
    requires limit<=left.len(),limit<=right.len(),
        left.take(cut(rule,left,limit) as int)==right.take(cut(rule,left,limit) as int),
    ensures cut(rule,left,limit)==cut(rule,right,limit),
{
    let k=cut(rule,left,limit);
    stop_cause(rule,left,limit);
    common(rule,left,right,k);
    if k<limit {saturated(rule,right,k,limit);}
}

pub struct ReadPrefix {pub bytes:Vec<u8>, pub body_reads:usize}
pub fn read<S:Stop>(policy:&S,c:&[u8],budget:usize)->(out:ReadPrefix)
    requires c.len()<=u32::MAX,budget<=4+c.len(),
    ensures ({
        let f=packet_game::packet_frame(c@);
        let k=cut(policy.rule(),f,budget as nat);
        &&& out.bytes@==f.take(k as int) && out.bytes.len()==k<=budget
        &&& out.body_reads==if k<4 {0int}else{k-4}
    }),
{
    let ghost f=packet_game::packet_frame(c@);
    let n=c.len() as u32;
    let mut bytes=Vec::new();
    let mut pos=0usize;
    let mut body_reads=0usize;
    while pos<budget
        invariant pos<=budget<=4+c.len(),c.len()<=u32::MAX,
            f==packet_game::packet_frame(c@),n==c.len(),
            bytes.len()==pos,bytes@==f.take(pos as int),cut(policy.rule(),f,pos as nat)==pos,
            body_reads==if pos<4 {0int}else{pos-4},
        decreases budget-pos,
    {
        if policy.stop(&bytes) {
            proof {saturated(policy.rule(),f,pos as nat,budget as nat);}
            return ReadPrefix{bytes,body_reads};
        }
        let b=match pos {
            0=>(n>>24) as u8,1=>(n>>16) as u8,2=>(n>>8) as u8,3=>n as u8,
            _=>{body_reads+=1;c[pos-4]},
        };
        proof {assert(offer::word_bytes(n).len()==4);assert(b==f[pos as int]);}
        bytes.push(b);
        assert(bytes@ =~= f.take(pos as int+1));
        pos+=1;
    }
    ReadPrefix{bytes,body_reads}
}

pub open spec fn stopped(rule:Rule,c:Seq<u8>,maximum:nat)->Seq<u8> {
    let f=packet_game::packet_frame(c);
    let limit=if maximum<=f.len(){maximum}else{f.len()};
    f.take(cut(rule,f,limit) as int)
}

// A public prior supplies the rule, cutoff and final vote for both arms.
pub open spec fn pullback<T>(rules:spec_fn(T)->Rule,budget:spec_fn(T)->nat,
    vote:spec_fn(T,Option<Seq<u8>>)->bool)->spec_fn(T,Option<Seq<u8>>)->bool {
    |t:T,reply:Option<Seq<u8>>|vote(t,match reply {
        None=>None,Some(c)=>Some(stopped(rules(t),c,budget(t))),
    })
}
}
