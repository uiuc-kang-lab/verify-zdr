//! Plaintext operands for the two direction-specific Noise send_config channels.
use vstd::prelude::*;
use confined_boundary::records;
#[cfg(verus_keep_ghost)]
use confined_boundary::packet_game as packet;
#[path="../padded-record/codec.rs"] mod codec;

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Direction { Initiator, Responder }
pub open spec fn response(d:Direction)->bool {d==Direction::Responder}
pub open spec fn nonsecret_record(d:Direction)->Seq<u8> {
    let id=seq![0u8,0,0,0,0,0,0,0];
    match d {Direction::Initiator=>packet::request(id,Seq::empty()),
        Direction::Responder=>packet::response(id,0,Seq::empty())}
}
/// A total interpretation of the two CV dummy functions. Only the public
/// direction and zero-string length influence its result, including outside
/// the padded profile. For admitted sizes it is an actual encoded empty record.
pub open spec fn alternate(d:Direction,z:Seq<u8>)->Seq<u8> {
    Seq::new(z.len(),|i:int| if i==3 {if response(d){10u8}else{9u8}}
        else if i==4 {if response(d){2u8}else{1u8}} else {0u8})
}
pub proof fn equations(d:Direction,m:Seq<u8>)
    ensures packet::zero(alternate(d,packet::zero(m)))==packet::zero(m),
{packet::zero_lengths(alternate(d,packet::zero(m)),m);}
pub open spec fn public_dummy(d:Direction,cap:u32)->Seq<u8> {
    alternate(d,Seq::new((4+codec::overhead(response(d))+cap) as nat,|_:int|0u8))
}

pub fn dummy(d:Direction,cap:u32)->(v:Vec<u8>)
    requires 1<=cap<=61440,
    ensures v@==public_dummy(d,cap),codec::formatted(v@,nonsecret_record(d),cap,response(d)),
{
    let is_response=match d {Direction::Initiator=>false,Direction::Responder=>true};
    let record=if is_response {vec![2u8,0,0,0,0,0,0,0,0,0]}else{vec![1u8,0,0,0,0,0,0,0,0]};
    proof { assert(record@ =~= nonsecret_record(d)); }
    let v=codec::encode(&record,cap,is_response).unwrap();
    proof {
        assert forall|i:int| 0<=i<v.len() implies v@[i]==public_dummy(d,cap)[i] by {
            if i==2 || i==3 {
                assert(256*(v@[2] as int)+v@[3] as int==record.len());
            } else if 4<=i<4+record.len() {
                assert(v@.subrange(4,4+record.len() as int)[i-4]==record@[i-4]);
            }
        }
        assert(v@ =~= public_dummy(d,cap));
    }
    v
}

pub open spec fn admitted(d:Direction,cap:u32,id:Seq<u8>,m:Seq<u8>)->bool {
    1<=cap<=61440 && (if response(d) {records::response_valid(m,id,cap as usize)}
        else{records::request_valid(m,cap as usize)})
}
pub fn submit(d:Direction,cap:u32,Ghost(id):Ghost<Seq<u8>>,record:&[u8])->(arms:(Vec<u8>,Vec<u8>))
    requires admitted(d,cap,id,record@),
    ensures ({
        let (a,b)=arms;
        &&& codec::formatted(a@,record@,cap,response(d))
        &&& codec::formatted(b@,nonsecret_record(d),cap,response(d))
        &&& b@==public_dummy(d,cap) && b@==alternate(d,packet::zero(a@))
        &&& packet::zero(a@)==packet::zero(b@)
    }),
{
    // This construction precedes every read of the private record.
    let right=dummy(d,cap);
    let is_response=match d {Direction::Initiator=>false,Direction::Responder=>true};
    let left=codec::encode(record,cap,is_response).unwrap();
    proof {
        assert(alternate(d,packet::zero(left@)) =~= public_dummy(d,cap));
        equations(d,left@);
    }
    (left,right)
}
}
