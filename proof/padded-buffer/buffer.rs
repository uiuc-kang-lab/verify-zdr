// Fixed-size slices can borrow the application's existing wiping owners.
use vstd::prelude::*;
#[path="../padded-record/codec.rs"] mod codec;
#[path="../../tee/boundary/src/records.rs"] mod records;

verus! {
#[derive(Clone,Copy)]
pub enum Direction { Request, Response([u8;8]) }

impl Direction {
    pub open spec fn permits(self,r:Seq<u8>,cap:u32)->bool {
        1<=cap<=61440 && match self {
            Self::Request=>records::request_valid(r,cap as usize),
            Self::Response(id)=>records::response_valid(r,id@,cap as usize),
        }
    }
    fn accepts(self,r:&[u8],cap:u32)->(ok:bool)
        ensures ok==self.permits(r@,cap),ok ==> codec::shape(r@,cap,self is Response),
    {
        if cap==0 || cap>61440 {return false;}
        match self {
            Self::Request=>records::validate_request(r,cap as usize),
            Self::Response(id)=>records::validate_response(r,&id,cap as usize).is_some(),
        }
    }
    fn extra(self)->(n:usize) ensures n==codec::overhead(self is Response), {
        match self {Self::Request=>9,Self::Response(_)=>10}
    }
}
pub fn encode_into(direction:Direction,cap:u32,record:&[u8],dst:&mut[u8])->(ok:bool)
    ensures ok==(direction.permits(record@,cap) && old(dst).len()==4+codec::overhead(direction is Response)+cap),
        !ok ==> final(dst)@==old(dst)@,ok ==> codec::formatted(final(dst)@,record@,cap,direction is Response),
{
    if !direction.accepts(record,cap) || dst.len()!=4+direction.extra()+cap as usize {return false;}
    let n=record.len();
    dst[0]=0;dst[1]=0;dst[2]=(n/256) as u8;dst[3]=(n%256) as u8;
    let mut i=4usize;
    while i<dst.len()
        invariant n==record.len(),4<=i<=dst.len(),dst.len()==old(dst).len(),dst@[0]==0,dst@[1]==0,
            n==256*(dst@[2] as int)+dst@[3] as int,
            forall|j:int| 4<=j<i ==> #[trigger] dst@[j]==(if j<4+n {record@[j-4]}else{0u8}),
        decreases dst.len()-i,
    {
        dst[i]=if i-4<n {record[i-4]}else{0};
        i+=1;
    }
    assert(dst@.subrange(4,4+n) =~= record@);
    true
}
pub fn decode_view<'a>(direction:Direction,cap:u32,p:&'a [u8])->(out:Option<&'a [u8]>)
    ensures out matches Some(r) ==> direction.permits(r@,cap) && codec::formatted(p@,r@,cap,direction is Response),
        forall|r:Seq<u8>| #[trigger] codec::formatted(p@,r,cap,direction is Response) && direction.permits(r,cap)
            ==> (out matches Some(v) && v@==r),
{
    if cap==0 || cap>61440 || p.len()!=4+direction.extra()+cap as usize || p[0]!=0 || p[1]!=0 {return None;}
    let n=256*(p[2] as usize)+p[3] as usize;
    if n>p.len()-4 {return None;}
    let record=&p[4..4+n];
    if !direction.accepts(record,cap) {return None;}
    let mut i=4+n;
    while i<p.len()
        invariant 4+n<=i<=p.len(),p.len()==4+codec::overhead(direction is Response)+cap,
            p@[0]==0,p@[1]==0,n==256*(p@[2] as int)+p@[3] as int,
            record@==p@.subrange(4,4+n),record.len()==n,direction.permits(record@,cap),codec::shape(record@,cap,direction is Response),
            forall|j:int| 4+n<=j<i ==> #[trigger] p@[j]==0,
        decreases p.len()-i,
    {
        if p[i]!=0 {
            assert forall|r:Seq<u8>| ! #[trigger] codec::formatted(p@,r,cap,direction is Response) by {
                if codec::formatted(p@,r,cap,direction is Response) {assert(r.len()==n);assert(p@[i as int]==0);}
            }
            return None;
        }
        i+=1;
    }
    assert(codec::formatted(p@,record@,cap,direction is Response));
    Some(record)
}
}
