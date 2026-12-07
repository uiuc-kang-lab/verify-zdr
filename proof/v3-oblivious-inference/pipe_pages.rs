//! Admission of an ordinary bounded write to a fixed-capacity anonymous pipe.
use crate::{addressed::{self,Address},experiment as e,retained_pipe as pipe};
use vstd::prelude::*;

verus! {

pub struct Page {pub offset:nat,pub len:nat,pub mergeable:bool}
pub open spec fn valid(p:Seq<Page>,page:nat,slots:nat)->bool {
    p.len()<=slots && forall|i:int| 0<=i<p.len() ==> {
        let s=#[trigger] p[i]; s.len>0 && s.offset+s.len<=page
    }
}
pub open spec fn bytes(p:Seq<Page>)->nat decreases p.len() {
    if p.len()==0 {0} else {p[0].len+bytes(p.drop_first())}
}

// A partial read changes offset and length in opposite directions. Only
// consuming the whole first buffer releases its slot.
pub open spec fn drain(p:Seq<Page>,n:nat)->Seq<Page> decreases p.len() {
    if p.len()==0 || n==0 {p}
    else if n<p[0].len {
        p.update(0,Page{offset:p[0].offset+n,len:(p[0].len-n) as nat,..p[0]})
    } else {drain(p.drop_first(),(n-p[0].len) as nat)}
}

pub open spec fn merge(p:Seq<Page>,page:nat,n:nat)->bool {
    p.len()>0 && p.last().mergeable && p.last().offset+p.last().len+n<=page
}
pub open spec fn admit(p:Seq<Page>,page:nat,slots:nat,n:nat)->bool {
    n==0 || merge(p,page,n) || p.len()<slots
}

pub proof fn drain_shape(p:Seq<Page>,page:nat,slots:nat,n:nat)
    requires valid(p,page,slots),
    ensures valid(drain(p,n),page,slots),drain(p,n).len()<=p.len(),
        bytes(drain(p,n))==(if n<bytes(p) {(bytes(p)-n) as nat} else {0}),
    decreases p.len(),
{
    if p.len()>0 && n>0 {
        let tail=p.drop_first();
        if n<p[0].len {
            assert(drain(p,n).drop_first() =~= tail);
            assert forall|i:int| 0<=i<drain(p,n).len() implies {
                let s=#[trigger] drain(p,n)[i]; s.len>0 && s.offset+s.len<=page
            } by { if i>0 {assert(drain(p,n)[i]==p[i]);} }
        } else {
            assert forall|i:int| 0<=i<tail.len() implies {
                let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
            } by {assert(tail[i]==p[i+1]);}
            drain_shape(tail,page,slots,(n-p[0].len) as nat);
        }
    }
}

// With a single writer, a read cannot create extra append space in the
// last page. Until a slot is freed, all initial write decisions persist.
pub proof fn after_drain(p:Seq<Page>,page:nat,slots:nat,n:nat,d:nat)
    requires valid(p,page,slots),slots>0,0<n<page,
    ensures admit(drain(p,d),page,slots,n)==
        (admit(p,page,slots,n) || (p.len()>0 && d>=p[0].len)),
{
    drain_shape(p,page,slots,d);
    if p.len()>0 && d>=p[0].len {
        let tail=p.drop_first();
        assert forall|i:int| 0<=i<tail.len() implies {
            let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
        } by {assert(tail[i]==p[i+1]);}
        drain_shape(tail,page,slots,(d-p[0].len) as nat);
    } else if p.len()>0 && d>0 {
        if p.len()>1 {assert(drain(p,d).last()==p.last());}
        else {assert(p.last()==p[0] && drain(p,d).last()==drain(p,d)[0]);}
    }
}

proof fn capacity(p:Seq<Page>,page:nat,slots:nat)
    requires valid(p,page,slots),
    ensures bytes(p)<=p.len()*page,
        p.len()>0 ==> bytes(p)<= (p.len()-1)*page+p.last().len,
    decreases p.len(),
{
    if p.len()>0 {
        let tail=p.drop_first();
        assert forall|i:int| 0<=i<tail.len() implies {
            let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
        } by {assert(tail[i]==p[i+1]);}
        capacity(tail,page,slots);
        assert(p.len()*page==tail.len()*page+page) by(nonlinear_arith) requires tail.len()+1==p.len();
        if tail.len()>0 {
            assert(tail.last()==p.last());
            assert((p.len()-1)*page==(tail.len()-1)*page+page) by(nonlinear_arith)
                requires tail.len()+1==p.len();
        } else {assert(p.last()==p[0]);}
    }
}

pub proof fn publication(owner:Address,q:e::State<()>,buf:Seq<u8>,p:Seq<Page>,page:nat,slots:nat)
    requires valid(p,page,slots),slots>0,bytes(p)==buf.len(),
        q.0.awaiting_receipt.contains_key(addressed::key(owner)),
        q.0.awaiting_receipt[addressed::key(owner)].record.len()<page,
    ensures ({
        let m=q.0.awaiting_receipt[addressed::key(owner)].record;
        let go=admit(p,page,slots,m.len());
        let start=pipe::waiting(owner,q,buf,false);
        let next=pipe::advance(owner,start,pipe::Tick{writer_done:true,grant:go,close_writer:false},slots*page);
        &&& next.1.buffered==if go {buf+m} else {buf}
        &&& next.1.held==if go {None} else {Some(m)}
    }),
{
    let n=q.0.awaiting_receipt[addressed::key(owner)].record.len();
    capacity(p,page,slots);
    assert(p.len()*page<=slots*page) by(nonlinear_arith) requires p.len()<=slots;
    if p.len()<slots {
        assert(p.len()*page+page<=slots*page) by(nonlinear_arith) requires p.len()<slots;
    } else if merge(p,page,n) {
        assert((p.len()-1)*page+page==p.len()*page) by(nonlinear_arith);
    }
    pipe::custody(owner,pipe::waiting(owner,q,buf,false),pipe::Tick{
        writer_done:true,grant:admit(p,page,slots,n),close_writer:false},slots*page);
}

// Truncate to the declared private-output bound. This is an internal
// coupling statistic; the simulator need not receive the private length.
pub open spec fn cutoff(p:Seq<Page>,page:nat,slots:nat,bound:nat)->nat {
    if p.len()<slots {bound}
    else if p.len()==0 || !p.last().mergeable {0}
    else {
        let free=(page-(p.last().offset+p.last().len)) as nat;
        if free<bound {free} else {bound}
    }
}

pub proof fn bounded_decision(p:Seq<Page>,page:nat,slots:nat,bound:nat,n:nat)
    requires valid(p,page,slots),slots>0,n<=bound<page,
    ensures cutoff(p,page,slots,bound)<=bound,
        admit(p,page,slots,n)==(n<=cutoff(p,page,slots,bound)),
{
    if p.len()>0 {assert(p.last()==p[p.len()-1]);}
}

pub proof fn all_lengths(l:Seq<Page>,r:Seq<Page>,page:nat,ls:nat,rs:nat,bound:nat)
    requires valid(l,page,ls),valid(r,page,rs),ls>0,rs>0,bound<page,
    ensures (cutoff(l,page,ls,bound)==cutoff(r,page,rs,bound)) ==
        (forall|n:nat| n<=bound ==> (#[trigger] admit(l,page,ls,n))==admit(r,page,rs,n)),
{
    let x=cutoff(l,page,ls,bound);let y=cutoff(r,page,rs,bound);
    bounded_decision(l,page,ls,bound,0); bounded_decision(r,page,rs,bound,0);
    if x==y {
        assert forall|n:nat| n<=bound implies (#[trigger] admit(l,page,ls,n))==admit(r,page,rs,n)
            by {bounded_decision(l,page,ls,bound,n); bounded_decision(r,page,rs,bound,n);}
    } else {
        let n=if x<y {x+1} else {y+1};
        bounded_decision(l,page,ls,bound,n); bounded_decision(r,page,rs,bound,n);
        assert(admit(l,page,ls,n)!=admit(r,page,rs,n));
    }
}

// At the two observed capacity extremes, the byte count alone suffices.
// A capacity-full fixture must have a full first AND last buffer.
pub proof fn capacity_full(p:Seq<Page>,page:nat,slots:nat,bound:nat,d:nat,n:nat)
    requires slots>0,0<n<=bound<page,valid(p,page,slots),bytes(p)==slots*page,
    ensures cutoff(p,page,slots,bound)==0,admit(drain(p,d),page,slots,n)==(d>=page),
{
    capacity(p,page,slots);
    if p.len()<slots {
        assert(p.len()*page<slots*page) by(nonlinear_arith) requires p.len()<slots,page>0;
    }
    let tail=p.drop_first();
    assert forall|i:int| 0<=i<tail.len() implies {
        let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
    } by {assert(tail[i]==p[i+1]);}
    capacity(tail,page,slots);
    assert(tail.len()*page+page==slots*page) by(nonlinear_arith) requires tail.len()+1==slots;
    assert((p.len()-1)*page+page==slots*page) by(nonlinear_arith) requires p.len()==slots;
    assert(p.last()==p[p.len()-1]);
    assert(p[0].len==page && p.last().len==page);
    after_drain(p,page,slots,n,d);
}
}

verus! {
// Resulting page layout of one admitted ordinary anonymous-pipe write
// smaller than a page. A newly allocated ordinary buffer can be merged.
pub open spec fn append(p:Seq<Page>,page:nat,n:nat)->Seq<Page> {
    if n==0 {p} else if merge(p,page,n) {
        p.update(p.len()-1,Page{len:p.last().len+n,..p.last()})
    } else {p.push(Page{offset:0,len:n,mergeable:true})}
}

pub proof fn append_shape(p:Seq<Page>,page:nat,slots:nat,n:nat)
    requires valid(p,page,slots),slots>0,n<page,admit(p,page,slots,n),
    ensures valid(append(p,page,n),page,slots),bytes(append(p,page,n))==bytes(p)+n,
    decreases p.len(),
{
    let out=append(p,page,n);
    if n>0 {
        assert forall|i:int| 0<=i<out.len() implies {
            let s=#[trigger] out[i]; s.len>0 && s.offset+s.len<=page
        } by {
            if i<out.len()-1 {assert(out[i]==p[i]);}
        }
        reveal_with_fuel(bytes,2);
        if p.len()>0 {
            let tail=p.drop_first();
            assert forall|i:int| 0<=i<tail.len() implies {
                let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
            } by {assert(tail[i]==p[i+1]);}
            if p.len()==1 && merge(p,page,n) {assert(out.len()==1);}
            else {
                if p.len()>1 {assert(p.last()==tail.last());}
                assert(out.drop_first() =~= append(tail,page,n));
                append_shape(tail,page,slots,n);
            }
        }
    }
}

// Reading any part of the old prefix leaves the same final geometry in
// both orders, except when it empties the old pipe and the earlier write
// extended the final old page. In that case only the early arm retains
// the old end offset, and the later arm appends to a fresh empty pipe.
pub proof fn append_drain(p:Seq<Page>,page:nat,slots:nat,n:nat,read:nat)
    requires valid(p,page,slots),slots>0,n<page,admit(p,page,slots,n),read<=bytes(p),
    ensures admit(drain(p,read),page,slots,n),
        (drain(append(p,page,n),read)==append(drain(p,read),page,n))==
            (n==0 || read<bytes(p) || !merge(p,page,n)),
    decreases p.len(),
{
    reveal_with_fuel(bytes,2);
    if p.len()>0 {assert(p[0].len>0);}
    if n>0 {after_drain(p,page,slots,n,read);}
    if p.len()==0 {assert(bytes(p)==0);}
    else if read>0 && n>0 {
        let tail=p.drop_first();
        assert forall|i:int| 0<=i<tail.len() implies {
            let s=#[trigger] tail[i]; s.len>0 && s.offset+s.len<=page
        } by {assert(tail[i]==p[i+1]);}
        if p.len()==1 {
            assert(p =~= seq![p[0]]);
            assert(bytes(p)==p[0].len);
            if read==p[0].len && merge(p,page,n) {
                reveal_with_fuel(drain,2);
                assert(p.last()==p[0]);
                assert(append(p,page,n)[0].len==read+n);
                assert(drain(p,read) =~= Seq::<Page>::empty());
                let l=drain(append(p,page,n),read);
                let r=append(drain(p,read),page,n);
                assert(l[0].offset==p[0].offset+read && r[0].offset==0);
            } else {
                reveal_with_fuel(drain,2);
                assert(drain(append(p,page,n),read) =~= append(drain(p,read),page,n));
            }
        } else {
            assert(p.last()==tail.last());
            assert(append(p,page,n).drop_first() =~= append(tail,page,n));
            assert(append(p,page,n)[0]==p[0]);
            if read>=p[0].len {
                append_drain(tail,page,slots,n,(read-p[0].len) as nat);
            } else {
                assert(drain(p,read).last()==p.last());
                assert(drain(append(p,page,n),read) =~= append(drain(p,read),page,n));
            }
        }
    }
}
}

verus! {
// Sequential successful byte drains, including zero-length reads, compose.
// Metadata queries do not drain any bytes and can be omitted here.
proof fn successive(p:Seq<Page>,x:nat,y:nat)
    ensures drain(drain(p,x),y)==drain(p,x+y),
    decreases p.len(),
{
    if p.len()>0 && x>0 && y>0 {
        if x>=p[0].len {successive(p.drop_first(),(x-p[0].len) as nat,y);}
        else {
            let mid=drain(p,x);
            assert(mid[0].len==p[0].len-x);
            assert(mid.drop_first() =~= p.drop_first());
            if x+y<p[0].len {
                assert(drain(mid,y) =~= drain(p,x+y));
            }
        }
    }
}

pub open spec fn drains(p:Seq<Page>,reads:Seq<nat>)->Seq<Page>
    decreases reads.len(),
{
    if reads.len()==0 {p} else {drains(drain(p,reads[0]),reads.drop_first())}
}
pub open spec fn consumed(reads:Seq<nat>)->nat decreases reads.len() {
    if reads.len()==0 {0} else {reads[0]+consumed(reads.drop_first())}
}
proof fn collapse(p:Seq<Page>,reads:Seq<nat>)
    ensures drains(p,reads)==drain(p,consumed(reads)),
    decreases reads.len(),
{
    if reads.len()>0 {
        collapse(drain(p,reads[0]),reads.drop_first());
        successive(p,reads[0],consumed(reads.drop_first()));
    }
}

// The reader owns the sole writer. After its six-byte startup message,
// any sequence of ordinary drains leaves room for the 57-byte report,
// even when the pipe has only one page slot.
pub proof fn receiver_report_space(page:nat,slots:nat,reads:Seq<nat>)
    requires page>=63, slots>0,
    ensures ({
        let ready=seq![Page{offset:0,len:6,mergeable:true}];
        admit(drains(ready,reads),page,slots,57)
    }),
{
    let ready=seq![Page{offset:0,len:6,mergeable:true}];
    assert(valid(ready,page,slots));
    assert(merge(ready,page,57));
    collapse(ready,reads);
    after_drain(ready,page,slots,57,consumed(reads));
}

pub proof fn caught_up_pages(p:Seq<Page>,page:nat,slots:nat,n:nat,reads:Seq<nat>)
    requires valid(p,page,slots),slots>0,n<page,admit(p,page,slots,n),consumed(reads)<=bytes(p),
    ensures valid(drains(append(p,page,n),reads),page,slots),
        valid(append(drains(p,reads),page,n),page,slots),
        bytes(drains(append(p,page,n),reads))==bytes(p)+n-consumed(reads),
        bytes(append(drains(p,reads),page,n))==bytes(p)+n-consumed(reads),
        admit(drains(p,reads),page,slots,n),
        (drains(append(p,page,n),reads)==append(drains(p,reads),page,n))==
            (n==0 || consumed(reads)<bytes(p) || !merge(p,page,n)),
{
    collapse(p,reads);
    collapse(append(p,page,n),reads);
    append_drain(p,page,slots,n,consumed(reads));
    append_shape(p,page,slots,n);
    drain_shape(p,page,slots,consumed(reads));
    drain_shape(append(p,page,n),page,slots,consumed(reads));
    append_shape(drains(p,reads),page,slots,n);
}
}
