//! An abstract decision over an already delivered public event projection.
use crate::causal_sizing::{decide,Decision,PublicSizing};
use vstd::prelude::*;
verus! {

/// Widths in bytes of the projected output stores of one invocation.
/// Complete is licensed only by the public projection's successful-return and
/// gap-free delivery evidence at the caller's decision cut.
pub enum Release {
    Missing,
    Complete { socket:usize, invocation:u64, widths:Vec<u8> },
}

pub open spec fn amount(s:Seq<u8>) -> nat decreases s.len() {
    if s.len()==0 { 0 } else { amount(s.drop_last()) + s.last() as nat }
}
pub open spec fn admitted(s:Seq<u8>) -> bool {
    forall|j:int| 0<=j<s.len() ==> #[trigger] s[j]==1u8 || s[j]==2u8
}

pub proof fn join(a:Seq<u8>,b:Seq<u8>)
    ensures amount(a+b)==amount(a)+amount(b),
        admitted(a) && admitted(b) ==> admitted(a+b),
    decreases b.len(),
{
    if b.len()>0 {
        join(a,b.drop_last());
        assert((a+b).drop_last() =~= a+b.drop_last());
    } else {assert(a+b =~= a);}
    assert forall|j:int|0<=j<(a+b).len() && admitted(a) && admitted(b)
        implies #[trigger] (a+b)[j]==1u8 || (a+b)[j]==2u8 by {
        if j>=a.len(){assert((a+b)[j]==b[j-a.len()]);}
    }
}

pub open spec fn rule(r:Release,invocation:u64,cap:u32,socket:usize) -> Option<u32> {
    match r {
        Release::Complete{socket:s,invocation:id,widths:w}
            if s==socket && id==invocation && admitted(w@) && amount(w@)<=cap =>
                Some(amount(w@) as u32),
        _ => None,
    }
}

struct Policy<'a> { r:&'a Release, invocation:u64, cap:u32 }
impl<'a> PublicSizing for Policy<'a> {
    type Past=(Release,u64,u32);
    closed spec fn past(&self)->Self::Past {(*self.r,self.invocation,self.cap)}
    open spec fn rule()->spec_fn(Self::Past,usize)->Option<u32> {
        |p:Self::Past,s:usize| rule(p.0,p.1,p.2,s)
    }
    fn choose(&self,socket:usize)->(out:Option<u32>) {
        let Release::Complete{socket:s,invocation:id,widths:w}=self.r else{return None};
        if *s!=socket || *id!=self.invocation {return None;}
        let mut n=0u32; let mut i=0usize;
        while i<w.len()
            invariant *self.r==(Release::Complete{socket,invocation:self.invocation,widths:*w}),
                i<=w.len(), n<=self.cap, n==amount(w@.take(i as int)),admitted(w@.take(i as int)),
            decreases w.len()-i,
        {
            let width=w[i];
            proof {
                assert(w@.take(i as int+1).drop_last() =~= w@.take(i as int));
                assert(w@.take(i as int+1).last()==w@[i as int]);
            }
            if width!=1 && width!=2 {assert(!admitted(w@));return None;}
            if self.cap-n < width as u32 {
                proof {
                    assert(w@ =~= w@.take(i as int+1)+w@.skip(i as int+1));
                    join(w@.take(i as int+1),w@.skip(i as int+1));
                }
                return None;
            }
            proof {
                assert(w@.take(i as int+1) =~= w@.take(i as int)+seq![width]);
                join(w@.take(i as int),seq![width]);
            }
            n+=width as u32;i+=1;
        }
        assert(w@.take(i as int) =~= w@);
        Some(n)
    }
}

pub fn decision(release:&Release,invocation:u64,cap:u32,socket:usize)->(out:Decision)
    ensures out.socket()==socket,out.body()==rule(*release,invocation,cap,socket),
{
    decide(&Policy{r:release,invocation,cap},socket)
}
}
