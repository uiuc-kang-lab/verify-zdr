//! Stock single-request CLI specialization of the public length-only operand.
use super::{codec,Direction,response,admitted};
#[cfg(verus_keep_ghost)]
use super::{alternate as generic_alternate,nonsecret_record};
use confined_boundary::records;
#[cfg(verus_keep_ghost)]
use confined_boundary::packet_game as packet;
use vstd::prelude::*;

verus! {
pub open spec fn zero_id()->Seq<u8> {seq![0u8,0,0,0,0,0,0,0]}
pub open spec fn one_token()->Seq<u8> {seq![90u8,78,82,49,0,0,0,1]}
pub open spec fn stock_record(d:Direction)->Seq<u8> {
    if response(d){nonsecret_record(d)}else{packet::request(zero_id(),one_token())}
}
pub open spec fn supported(d:Direction,cap:u32)->bool {
    1<=cap<=61440 && (!response(d) ==> cap>=8)
}
pub open spec fn alternate(d:Direction,z:Seq<u8>)->Seq<u8> {
    if response(d) || z.len()<21 {generic_alternate(d,z)} else {
        Seq::new(z.len(),|i:int|if i==3{17u8}else if i==4 || i==20{1u8}
            else if 13<=i<17{one_token()[i-13]}else{0u8})
    }
}
pub open spec fn public_operand(d:Direction,cap:u32)->Seq<u8> {
    alternate(d,Seq::new((4+codec::overhead(response(d))+cap) as nat,|_:int|0u8))
}
pub proof fn equation(d:Direction,m:Seq<u8>)
    ensures packet::zero(alternate(d,packet::zero(m)))==packet::zero(m),
{packet::zero_lengths(alternate(d,packet::zero(m)),m);}

pub fn dummy(d:Direction,cap:u32)->(v:Vec<u8>)
    requires supported(d,cap),
    ensures v@==public_operand(d,cap),codec::formatted(v@,stock_record(d),cap,response(d)),
{
    match d {
        Direction::Responder=>super::dummy(d,cap),
        Direction::Initiator=>{
            let r=vec![1u8,0,0,0,0,0,0,0,0,90,78,82,49,0,0,0,1];
            proof {assert(r@ =~= stock_record(d));}
            let out=codec::encode(&r,cap,false).unwrap();
            proof {
                assert forall|i:int| 0<=i<out.len() implies out@[i]==public_operand(d,cap)[i] by {
                    if i==2 || i==3 {assert(256*(out@[2] as int)+out@[3] as int==r.len());}
                    else if 4<=i<4+r.len() {assert(out@.subrange(4,4+r.len() as int)[i-4]==r@[i-4]);}
                }
                assert(out@ =~= public_operand(d,cap));
            }
            out
        },
    }
}

/// Decode the actual padded operand and run the stock record and token validators.
pub fn validate(d:Direction,cap:u32,p:&[u8])->(accepted:bool)
    requires supported(d,cap),codec::formatted(p@,stock_record(d),cap,response(d)),
    ensures accepted,
{
    let is_resp=match d {Direction::Initiator=>false,Direction::Responder=>true};
    let r=codec::decode(p,cap,is_resp).unwrap();
    if is_resp {
        let id=[0u8;8];
        proof {assert(id@ =~= zero_id());}
        records::validate_response(&r,&id,cap as usize)==Some(0u8)
    } else {
        let ok=records::validate_request(&r,cap as usize);
        let body=&r[9..];
        proof {assert(body@ =~= one_token());}
        ok && body.len()==8 && records::inference_tokens(body,16384,256)==Some(1u32)
    }
}

pub fn submit(d:Direction,cap:u32,record:&[u8])->(arms:(Vec<u8>,Vec<u8>))
    requires supported(d,cap),admitted(d,cap,zero_id(),record@),
    ensures ({
        let (a,b)=arms;
        &&& codec::formatted(a@,record@,cap,response(d)) && codec::formatted(b@,stock_record(d),cap,response(d))
        &&& b@==public_operand(d,cap) && b@==alternate(d,packet::zero(a@))
        &&& packet::zero(a@)==packet::zero(b@)
    }),
{
    let right=dummy(d,cap);
    let _accepted=validate(d,cap,&right);
    let is_resp=match d {Direction::Initiator=>false,Direction::Responder=>true};
    let left=codec::encode(record,cap,is_resp).unwrap();
    proof {
        assert(alternate(d,packet::zero(left@)) =~= public_operand(d,cap));
        equation(d,left@);
    }
    (left,right)
}
}
