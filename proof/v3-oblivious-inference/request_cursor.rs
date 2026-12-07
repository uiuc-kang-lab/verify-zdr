//! Stopped sender progress under a coupled sequence of TCP write capacities.
use vstd::prelude::*;

verus! {
pub enum Attempt { Capacity(nat), Interrupted, Failure }
pub struct Cursors {
    pub single:nat, pub split:nat, pub capacity:nat, pub wasted:nat,
    pub failed:bool,
}

pub open spec fn at_most(x:nat, cap:nat)->nat { if x<cap {x} else {cap} }

// Capacity is the prefix a call can accept, capped by the offered slice.
// A zero return on a nonempty request terminates the writer, just as the
// native transfer loop does. completed cursors never advance again.
pub open spec fn step(s:Cursors, a:Attempt, header:nat, full:nat)->Cursors {
    if s.failed || s.split==full {s} else {match a {
        Attempt::Interrupted => s,
        Attempt::Capacity(n) if n==0 => Cursors{failed:true,..s},
        Attempt::Failure => Cursors{failed:true,..s},
        Attempt::Capacity(n) => {
            let limit=if s.split<header {header} else {full};
            let split=at_most(s.split+n,limit);
            let lost=if s.split<header && header<s.split+n {(s.split+n-header) as nat} else {0nat};
            Cursors{single:at_most(s.single+n,full),split,capacity:s.capacity+n,
                    wasted:s.wasted+lost,failed:false}
        },
    }}
}

pub open spec fn run(t:Seq<Attempt>, header:nat, full:nat)->Cursors
    decreases t.len(),
{
    if t.len()==0 {Cursors{single:0,split:0,capacity:0,wasted:0,failed:false}}
    else {step(run(t.drop_last(),header,full),t.last(),header,full)}
}

// All loss of useful capacity before the split writer finishes comes from
// the one call that fills its header. Saturation handles excess capacity on
// a final body write. This holds at every finite cut, including after error.
pub proof fn stopped(t:Seq<Attempt>, header:nat, full:nat)
    requires 0<header<full,
    ensures ({
        let s=run(t,header,full);
        &&& s.wasted<=s.capacity
        &&& s.single==at_most(s.capacity,full)
        &&& s.split==at_most((s.capacity-s.wasted) as nat,full)
        &&& s.split<=s.single<=full
        &&& s.split<header ==> s.wasted==0
        &&& s.split==full ==> s.single==full
    }),
    decreases t.len(),
{
    if t.len()>0 {
        stopped(t.drop_last(),header,full);
        let s=run(t.drop_last(),header,full);
        match t.last() {
            Attempt::Capacity(n) if n>0 && !s.failed => {
                if s.split<header {assert(s.split==s.capacity);}
            },
            _=>{},
        }
    }
}

// At the first cut where the single cursor is complete, excess capacity
// beyond the full length already offsets part (possibly all) of the loss.
pub proof fn remaining_after_single(t:Seq<Attempt>, header:nat, full:nat)
    requires 0<header<full, run(t,header,full).single==full,
    ensures ({
        let s=run(t,header,full);
        let extra=(s.capacity-full) as nat;
        &&& full<=s.capacity
        &&& full-s.split==(if s.wasted>extra {s.wasted-extra} else {0int})
        &&& full-s.split<=full-header
    })
{
    stopped(t,header,full);
}

pub proof fn first_transfer(header:nat,full:nat,n:nat)
    requires 0<header<full,n>=full,
    ensures ({
        let s=run(seq![Attempt::Capacity(n)],header,full);
        s.split==header && s.single==full
    })
{
    reveal_with_fuel(run,2);
}
}

verus! {
// A reached host action can stop, receive a bounded chunk, or append a
// public observation with zero bytes. Its tape is captured by the policy.
// Per-call times and failures supplied through E must have a common
// causal driver for this projection to apply.
pub type Reads<E> = Seq<(E,Seq<u8>)>;
pub type Policy<E> = spec_fn(Reads<E>)->Option<(E,nat)>;

pub open spec fn read_run<E>(wire:Seq<u8>, pos:nat, history:Reads<E>,
                             policy:Policy<E>, fuel:nat)->(Reads<E>,nat)
    decreases fuel,
{
    if fuel==0 { (history,pos) } else {
        match policy(history) {
            None => (history,pos),
            Some((event,n)) => {
                let end=at_most(pos+n,wire.len());
                let chunk=wire.subrange(pos as int,end as int);
                read_run(wire,end,history.push((event,chunk)),policy,(fuel-1) as nat)
            },
        }
    }
}

// Prefix agreement is needed only as far as the reference execution
// actually reads, even when all later actions depend on earlier bytes.
pub proof fn stopped_reads<E>(a:Seq<u8>, b:Seq<u8>, pos:nat, history:Reads<E>,
                              policy:Policy<E>, fuel:nat)
    requires a.len()==b.len(),pos<=a.len(),
    ensures ({
        let left=read_run(a,pos,history,policy,fuel);
        &&& pos<=left.1<=a.len()
        &&& a.take(left.1 as int)==b.take(left.1 as int) ==>
                left==read_run(b,pos,history,policy,fuel)
    }),
    decreases fuel,
{
    if fuel>0 {
        if let Some((event,n))=policy(history) {
            let end=at_most(pos+n,a.len());
            let chunk=a.subrange(pos as int,end as int);
            let prefix=history.push((event,chunk));
            let k=(fuel-1) as nat;
            stopped_reads(a,b,end,prefix,policy,k);
            let consumed=read_run(a,end,prefix,policy,k).1;
            if a.take(consumed as int)==b.take(consumed as int) {
                assert(a.subrange(pos as int,end as int) =~= b.subrange(pos as int,end as int)) by {
                    assert forall|i:int| pos<=i<end implies a[i]==b[i] by {
                        assert(a[i]==a.take(consumed as int)[i]);
                        assert(b[i]==b.take(consumed as int)[i]);
                    }
                }
            }
        }
    }
}

pub proof fn header_only_stop<E>(cipher:Seq<u8>, other:Seq<u8>, policy:Policy<E>,fuel:nat)
    requires cipher.len()==1081,other.len()==1081,
    ensures ({
        let header=seq![0u8,0,4,57];
        let view=read_run(header+cipher,0,Seq::empty(),policy,fuel);
        view.1<=4 ==> view==read_run(header+other,0,Seq::empty(),policy,fuel)
    }),
{
    let header=seq![0u8,0,4,57];
    let a=header+cipher;
    let b=header+other;
    stopped_reads(a,b,0,Seq::empty(),policy,fuel);
    let n=read_run(a,0,Seq::empty(),policy,fuel).1;
    if n<=4 {assert(a.take(n as int) =~= b.take(n as int));}
}
}

verus! {
pub open spec fn returned<E>(rows:Reads<E>)->Seq<u8> decreases rows.len() {
    if rows.len()==0 {Seq::empty()} else {returned(rows.drop_last())+rows.last().1}
}
proof fn delivered_prefix<E>(wire:Seq<u8>,pos:nat,h:Reads<E>,p:Policy<E>,k:nat)
    requires pos<=wire.len(),
    ensures ({
        let out=read_run(wire,pos,h,p,k);
        &&& pos<=out.1<=wire.len()
        &&& returned(out.0)==returned(h)+wire.subrange(pos as int,out.1 as int)
    }),
    decreases k,
{
    if k>0 {
        if let Some((event,n))=p(h) {
            let end=at_most(pos+n,wire.len());
            let chunk=wire.subrange(pos as int,end as int);
            let next=h.push((event,chunk));
            assert(next.drop_last() =~= h);
            delivered_prefix(wire,end,next,p,(k-1) as nat);
            let last=read_run(wire,end,next,p,(k-1) as nat).1;
            assert((returned(h)+chunk)+wire.subrange(end as int,last as int)
                   =~= returned(h)+wire.subrange(pos as int,last as int));
        } else {assert(wire.subrange(pos as int,pos as int) =~= Seq::<u8>::empty());}
    } else {assert(wire.subrange(pos as int,pos as int) =~= Seq::<u8>::empty());}
}

pub proof fn exact_read_difference<E>(a:Seq<u8>,b:Seq<u8>,p:Policy<E>,k:nat)
    requires a.len()==b.len(),
    ensures ({
        let x=read_run(a,0,Seq::empty(),p,k);
        let y=read_run(b,0,Seq::empty(),p,k);
        (x.0!=y.0) == (a.take(x.1 as int)!=b.take(x.1 as int))
    }),
{
    let h=Seq::empty();
    let x=read_run(a,0,h,p,k);
    let y=read_run(b,0,h,p,k);
    stopped_reads(a,b,0,h,p,k);
    if x.0==y.0 {
        delivered_prefix(a,0,h,p,k);
        delivered_prefix(b,0,h,p,k);
        assert(returned(x.0) =~= a.take(x.1 as int));
        assert(returned(y.0) =~= b.take(y.1 as int));
        assert(x.1==y.1);
    }
}
}

#[path="release_jitter.rs"]
mod release_jitter;

verus! {
// For a coupling of the two timed receive laws, compare both byte strings
// through the left driver first. Charge a right-driver change only if its
// stopped output on the right wire changes. The union pays once per row.
pub proof fn stopped_receive_bound<E>(n:nat,a:spec_fn(nat)->Seq<u8>,b:spec_fn(nat)->Seq<u8>,
    left:spec_fn(nat)->Policy<E>,right:spec_fn(nat)->Policy<E>,fuel:spec_fn(nat)->nat,
    test:spec_fn(Reads<E>)->bool)
    requires forall|i:nat| (#[trigger] a(i)).len()==b(i).len(),
    ensures ({
        let x=|i:nat| read_run(a(i),0,Seq::empty(),left(i),fuel(i));
        let y=|i:nat| read_run(b(i),0,Seq::empty(),right(i),fuel(i));
        let bad=|i:nat| a(i).take(x(i).1 as int)!=b(i).take(x(i).1 as int)
            || read_run(b(i),0,Seq::empty(),left(i),fuel(i)).0!=y(i).0;
        let d=release_jitter::line(0,n,bad);
        let l=release_jitter::line(0,n,|i:nat| test(x(i).0));
        let r=release_jitter::line(0,n,|i:nat| test(y(i).0));
        l<=r+d && r<=l+d
    }),
{
    let x=|i:nat| read_run(a(i),0,Seq::empty(),left(i),fuel(i));
    let y=|i:nat| read_run(b(i),0,Seq::empty(),right(i),fuel(i));
    let l=|i:nat| test(x(i).0);
    let r=|i:nat| test(y(i).0);
    let bad=|i:nat| a(i).take(x(i).1 as int)!=b(i).take(x(i).1 as int)
        || read_run(b(i),0,Seq::empty(),left(i),fuel(i)).0!=y(i).0;
    assert forall|i:nat| (#[trigger] l(i))!=r(i) implies bad(i) by {
        exact_read_difference(a(i),b(i),left(i),fuel(i));
    }
    release_jitter::line_residual(0,n,l,r,bad);
}
}
