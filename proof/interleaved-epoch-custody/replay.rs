use vstd::prelude::*;
use crate::{book,alias,ledger};
use ledger::{Event,Row,Kind};

verus! {

// Unlike the single-stop result this compares two independently certified times
// on a common tape. Lease labels may be equal, and both inputs may name aliases.
pub proof fn timed_exclusion(xs:Seq<Event>,n:int,m:int,sa:u64,sb:u64,a:u64,b:u64,
    oa:u64,ob:u64,ta:u64,tb:u64,ca:usize,cb:usize,ra:Seq<Row>,rb:Seq<Row>,i:int,j:int)
    requires 0<=n<=m<=xs.len(), a!=b, book::index(ra.len(),i),book::index(rb.len(),j),
        ledger::candidate(xs.take(n),sa,oa,ta,ca,a,ra),
        ledger::candidate(xs.take(m),sb,ob,tb,cb,b,rb), ra[i].frame==rb[j].frame
    ensures ra[i].allocation < rb[j].source,
        n <= rb[j].allocation < rb[j].clear < m,
        ra[i].allocation < rb[j].allocation,
        n < m
{
    let x=ra[i]; let y=rb[j]; let left=xs.take(n); let right=xs.take(m);
    assert(ledger::row_ok(left,sa,ledger::lo(sa)+i,a,ta,ca,x));
    assert(ledger::row_ok(right,sb,ledger::lo(sb)+j,b,tb,cb,y));
    assert(right[x.allocation as int]==left[x.allocation as int]);
    assert(x.allocation!=y.allocation);
    if y.source <= x.allocation {
        if y.source < x.allocation {
            assert(ledger::allowed(right[x.allocation as int],x.allocation as int,y,
                right[y.source as int].batch,ledger::lo(sb)+j,b));
        } else {assert(right[y.source as int].kind==Kind::Remove);}
        assert(false);
    }
    if y.allocation<n {
        assert(left[y.allocation as int]==right[y.allocation as int]);
        assert(ledger::allowed(left[y.allocation as int],y.allocation as int,x,
            left[x.source as int].batch,ledger::lo(sa)+i,a));
        assert(false);
    }
}

// Physical pins come from the complete active epoch inventory. In particular an
// epoch which has not cancelled yet still pins every frame in its enrollment.
#[derive(Copy,Clone)]
pub struct Pin { pub epoch:u64, pub frame:u64 }
pub open spec fn pin_free(ps:Seq<Pin>, id:u64, rs:Seq<Row>) -> bool {
    forall|i:int,j:int| book::index(ps.len(),i) && book::index(rs.len(),j) && (#[trigger] ps[i]).epoch!=id
        ==> ps[i].frame != (#[trigger] rs[j]).frame
}
pub fn no_foreign_pin(ps:&[Pin],id:u64,rs:&[Row]) -> (ok:bool)
    ensures ok==pin_free(ps@,id,rs@)
{
    let mut i=0;
    while i<ps.len()
        invariant i<=ps.len(), forall|k:int,j:int| 0<=k<i && book::index(rs@.len(),j)
            && (#[trigger] ps@[k]).epoch!=id ==> ps@[k].frame != (#[trigger] rs@[j]).frame
        decreases ps.len()-i
    {
        if ps[i].epoch!=id {
            let mut j=0;
            while j<rs.len()
                invariant i<ps.len(),j<=rs.len(), ps@[i as int].epoch!=id,
                    forall|h:int| 0<=h<j ==> ps@[i as int].frame != (#[trigger] rs@[h]).frame
                decreases rs.len()-j
            {
                if ps[i].frame== rs[j].frame {
                    assert(!pin_free(ps@,id,rs@)) by {
                        if pin_free(ps@,id,rs@) {assert(ps@[i as int].frame!=rs@[j as int].frame);}
                    }
                    return false;
                }
                j+=1;
            }
        }
        i+=1;
    }
    true
}
pub open spec fn complete(b:book::Book,ps:Seq<Pin>) -> bool {
    (forall|i:int| book::index(ps.len(),i) ==> {
        let p=#[trigger] ps[i]; book::active(b,p.epoch)
        && exists|j:int| book::index(b.epochs[p.epoch].claims.len(),j)
             && (#[trigger] b.epochs[p.epoch].claims[j]).frame==p.frame
    }) && (forall|k:u64,j:int| book::active(b,k) && book::index(b.epochs[k].claims.len(),j)
        ==> exists|i:int| book::index(ps.len(),i) && (#[trigger] ps[i]).epoch==k
                         && ps[i].frame==(#[trigger] b.epochs[k].claims[j]).frame)
}
pub proof fn pin_correspondence(b:book::Book,ps:Seq<Pin>,id:u64,rs:Seq<Row>)
    requires complete(b,ps)
    ensures pin_free(ps,id,rs) == book::foreign_clear(b,id,rs)
{
    if pin_free(ps,id,rs) {
        assert forall|k:u64,j:int| k!=id && book::active(b,k) && book::index(b.epochs[k].claims.len(),j)
            implies !book::contains_frame(rs,(#[trigger] b.epochs[k].claims[j]).frame) by {
            let f=b.epochs[k].claims[j].frame;
            let i=choose|i:int| book::index(ps.len(),i) && (#[trigger] ps[i]).epoch==k && ps[i].frame==f;
            if book::contains_frame(rs,f) {
                let h=choose|j:int| book::index(rs.len(),j) && (#[trigger] rs[j]).frame==f;
                assert(ps[i].frame!=rs[h].frame);
            }
        }
    }
    if book::foreign_clear(b,id,rs) {
        assert forall|i:int,j:int| book::index(ps.len(),i) && book::index(rs.len(),j) && (#[trigger] ps[i]).epoch!=id
            implies ps[i].frame!=(#[trigger] rs[j]).frame by {
            let p=ps[i];
            let h=choose|h:int| book::index(b.epochs[p.epoch].claims.len(),h)
             && (#[trigger] b.epochs[p.epoch].claims[h]).frame==p.frame;
            assert(!book::contains_frame(rs,b.epochs[p.epoch].claims[h].frame));
            if p.frame==rs[j].frame {assert(book::contains_frame(rs,p.frame));}
        }
    }
}

pub struct Submission<'a> {
    pub sp:u64, pub epoch:u64, pub owner:u64, pub recipient:u64, pub cancel:usize, pub rows:&'a [Row],
}
pub fn checked_successor(xs:&[Event], cut:usize, a:Submission, b:Submission) -> (ok:bool)
    ensures ok == (cut<=xs.len() && a.epoch!=b.epoch && a.recipient==b.owner
        && ledger::candidate(xs@.take(cut as int),a.sp,a.owner,a.recipient,a.cancel,a.epoch,a.rows@)
        && ledger::candidate(xs@,b.sp,b.owner,b.recipient,b.cancel,b.epoch,b.rows@)),
        ok ==> forall|i:int,j:int| book::index(a.rows@.len(),i) && book::index(b.rows@.len(),j)
            && (#[trigger] a.rows@[i]).frame==(#[trigger] b.rows@[j]).frame ==>
            a.rows@[i].allocation < b.rows@[j].source && cut <= b.rows@[j].allocation < xs.len()
{
    if cut>xs.len() || a.epoch==b.epoch || a.recipient!=b.owner {return false;}
    let prefix=&xs[..cut];
    let pass=ledger::check(prefix,a.sp,a.owner,a.recipient,a.cancel,a.epoch,a.rows)
        && ledger::check(xs,b.sp,b.owner,b.recipient,b.cancel,b.epoch,b.rows);
    if pass {
        proof {
            assert(prefix@ =~= xs@.take(cut as int));
            assert(xs@.take(xs.len() as int) =~= xs@);
            assert forall|i:int,j:int| book::index(a.rows@.len(),i) && book::index(b.rows@.len(),j)
                && (#[trigger] a.rows@[i]).frame==(#[trigger] b.rows@[j]).frame implies
                a.rows@[i].allocation < b.rows@[j].source && cut <= b.rows@[j].allocation < xs.len() by {
                timed_exclusion(xs@,cut as int,xs.len() as int,a.sp,b.sp,a.epoch,b.epoch,a.owner,b.owner,a.recipient,b.recipient,
                                a.cancel,b.cancel,a.rows@,b.rows@,i,j);
            }
        }
    }
    pass
}
}
