//! Experimental authenticated plaintext envelope for fixed public body limits.
use vstd::prelude::*;

verus! {
pub open spec fn overhead(response:bool)->nat { if response {10} else {9} }
pub open spec fn shape(r:Seq<u8>,limit:u32,response:bool)->bool {
    &&& 1<=limit<=61440
    &&& overhead(response)<=r.len()<=overhead(response)+limit
    &&& if response {r[0]==2 && r[9]<=3 && (r[9]!=0 ==> r.len()==10)} else {r[0]==1}
}
pub open spec fn formatted(p:Seq<u8>,r:Seq<u8>,limit:u32,response:bool)->bool {
    &&& shape(r,limit,response)
    &&& p.len()==4+overhead(response)+limit
    &&& p[0]==0 && p[1]==0 && 256*(p[2] as int)+p[3] as int==r.len()
    &&& p.subrange(4,4+r.len() as int)==r
    &&& forall|i:int| 4+r.len()<=i<p.len() ==> #[trigger] p[i]==0
}
fn fits(r:&[u8],limit:u32,response:bool)->(ok:bool)
    ensures ok==shape(r@,limit,response),
{
    let header=if response {10usize}else{9usize};
    1<=limit && limit<=61440 && header<=r.len() && r.len()-header<=limit as usize
        && if response {r[0]==2 && r[9]<=3 && (r[9]==0 || r.len()==10)} else {r[0]==1}
}
pub fn encode(record:&[u8],limit:u32,response:bool)->(out:Option<Vec<u8>>)
    ensures out.is_some()==shape(record@,limit,response),
        out matches Some(p) ==> formatted(p@,record@,limit,response),
{
    if !fits(record,limit,response) {return None;}
    let n=record.len();
    let header=if response {10usize}else{9usize};
    let end=4+header+limit as usize;
    let mut p=Vec::with_capacity(end);
    p.push(0);p.push(0);p.push((n/256) as u8);p.push((n%256) as u8);
    p.extend_from_slice(record);
    assert(p@.subrange(4,4+n) =~= record@);
    while p.len()<end
        invariant 4+n<=p.len()<=end, p@[0]==0,p@[1]==0,
            256*(p@[2] as int)+p@[3] as int==n,p@.subrange(4,4+n)==record@,
            forall|i:int| 4+n<=i<p.len() ==> #[trigger] p@[i]==0,
        decreases end-p.len(),
    {
        let ghost before=p@;p.push(0);
        assert(p@.subrange(4,4+n) =~= before.subrange(4,4+n));
    }
    Some(p)
}
pub fn decode(padded:&[u8],limit:u32,response:bool)->(out:Option<Vec<u8>>)
    ensures out matches Some(r) ==> formatted(padded@,r@,limit,response),
        forall|r:Seq<u8>| #[trigger] formatted(padded@,r,limit,response) ==> (out matches Some(v) && v@==r),
{
    if limit==0 || limit>61440 {return None;}
    let header=if response {10usize}else{9usize};
    if padded.len()!=4+header+limit as usize || padded[0]!=0 || padded[1]!=0 {return None;}
    let n=256*(padded[2] as usize)+padded[3] as usize;
    if n<header || n>padded.len()-4 {return None;}
    let record=&padded[4..4+n];
    if !fits(record,limit,response) {return None;}
    let mut i=4+n;
    while i<padded.len()
        invariant 4+n<=i<=padded.len(), padded.len()==4+overhead(response)+limit,
            padded@[0]==0,padded@[1]==0,n==256*(padded@[2] as int)+padded@[3] as int,
            record@==padded@.subrange(4,4+n),record.len()==n,shape(record@,limit,response),
            forall|j:int| 4+n<=j<i ==> #[trigger] padded@[j]==0,
        decreases padded.len()-i,
    {
        if padded[i]!=0 {
            assert forall|r:Seq<u8>| ! #[trigger] formatted(padded@,r,limit,response) by {
                if formatted(padded@,r,limit,response) {assert(r.len()==n);assert(padded@[i as int]==0);}
            }
            return None;
        }
        i+=1;
    }
    let mut out=Vec::with_capacity(n);
    out.extend_from_slice(record);
    assert(out@ =~= record@);
    assert(padded@.subrange(4,4+out.len()) == out@);
    assert forall|j:int| 4+out.len()<=j<padded.len() implies #[trigger] padded@[j]==0 by {}
    assert(formatted(padded@,out@,limit,response));
    Some(out)
}
}
