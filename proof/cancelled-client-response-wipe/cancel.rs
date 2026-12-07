use vstd::prelude::*;
verus! {
PRODUCTION_RESPONSE_VALID

pub proof fn authenticated_cancelled_record(
    bytes:Seq<u8>, request_id:Seq<u8>, maximum:usize, returned_code:u8)
    requires response_valid(bytes,request_id,maximum), returned_code==bytes[9], returned_code==2,
    ensures bytes.len()==10, bytes[0]==2, bytes[9]==2, bytes.subrange(1,9)==request_id,
            bytes.subrange(10,bytes.len() as int).len()==0,
{
    assert(bytes.subrange(1,9) =~= request_id);
}
}
