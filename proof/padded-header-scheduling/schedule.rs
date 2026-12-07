//! Candidate versioned format. No code in this article changes the deployed protocol.
use vstd::prelude::*;
#[path="../../tee/boundary/src/offer.rs"] mod offer;
#[path="../../tee/boundary/src/records.rs"] mod records;
#[path="../padded-record/codec.rs"] mod codec;

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Role { Request, Response }
pub open spec fn overhead(role:Role)->usize {
    match role {Role::Request=>records::REQUEST_HEADER,Role::Response=>records::RESPONSE_HEADER}
}
pub open spec fn admitted(role:Role,cap:u32,id:Seq<u8>,record:Seq<u8>)->bool {
    0<cap<=offer::MAX_APPLICATION && match role {
        Role::Request=>records::request_valid(record,cap as usize),
        Role::Response=>records::response_valid(record,id,cap as usize),
    }
}
pub open spec fn envelope(role:Role,cap:u32,record:Seq<u8>)->Seq<u8> {
    offer::word_bytes(record.len() as u32) + record +
        Seq::new((overhead(role) + cap - record.len()) as nat,|_:int|0u8)
}
pub open spec fn predicted(role:Role,cap:u32)->u32 { (4 + overhead(role) + cap + 16) as u32 }

/// Input is public. This can run immediately after the padded-version caps and role are known.
pub fn header(role:Role,cap:u32)->(out:Option<[u8;4]>)
    ensures out.is_some()==(0<cap<=offer::MAX_APPLICATION),
        out matches Some(h) ==> h@==offer::word_bytes(predicted(role,cap)) && offer::word(h@,0)==predicted(role,cap),
{
    if cap==0 || cap>offer::MAX_APPLICATION {return None;}
    let extra=match role {Role::Request=>29u32,Role::Response=>30u32};
    let mut h=[0u8;4];
    offer::write_word(&mut h,0,cap+extra);
    proof {assert(h@.subrange(0,4) =~= h@);}
    Some(h)
}
pub proof fn exact(role:Role,cap:u32,id:Seq<u8>,record:Seq<u8>)
    requires admitted(role,cap,id,record),
    ensures envelope(role,cap,record).len()+16==predicted(role,cap),
        envelope(role,cap,record).subrange(4,4+record.len() as int)==record,
        record.len()<=cap+overhead(role),
{
    let p=envelope(role,cap,record);
    assert(p.subrange(4,4+record.len() as int) =~= record);
}
/// Compute the simulator header before calling the actual experimental encoder.
pub fn encode_with_header(role:Role,cap:u32,id:Ghost<Seq<u8>>,record:&[u8])->(out:([u8;4],Vec<u8>))
    requires admitted(role,cap,id@,record@),
    ensures out.0@==offer::word_bytes(predicted(role,cap)),offer::word(out.0@,0)==out.1@.len()+16,
        codec::formatted(out.1@,record@,cap,role==Role::Response),
{
    let outer=header(role,cap).unwrap();
    let response=match role {Role::Request=>false,Role::Response=>true};
    let inner=codec::encode(record,cap,response).unwrap();
    (outer,inner)
}

pub proof fn limits()
    ensures predicted(Role::Request,61440)==61469,predicted(Role::Response,61440)==61470,
        predicted(Role::Request,61437)==61466,predicted(Role::Response,61436)==61466,
        predicted(Role::Request,61438)>61466,predicted(Role::Response,61437)>61466,
{}

/// A cut records public socket progress. None represents an unreached read;
/// a reached zero-byte completion remains Some(empty).
pub enum Cut { Absent, Returned(nat,nat) }
pub open spec fn legal(c:Cut)->bool {
    match c {Cut::Absent=>true,Cut::Returned(offset,n)=>offset+n<=4}
}
pub open spec fn read(h:Seq<u8>,c:Cut)->Option<Seq<u8>> {
    match c {Cut::Absent=>None,Cut::Returned(offset,n)=>Some(h.subrange(offset as int,(offset+n) as int))}
}
pub open spec fn actual(role:Role,cap:u32,record:Seq<u8>,c:Cut)->Option<Seq<u8>> {
    read(offer::word_bytes((envelope(role,cap,record).len()+16) as u32),c)
}
pub open spec fn simulate(role:Role,cap:u32,c:Cut)->Option<Seq<u8>> {
    read(offer::word_bytes(predicted(role,cap)),c)
}
pub proof fn every_deadline(role:Role,cap:u32,id:Seq<u8>,record:Seq<u8>,c:Cut)
    requires admitted(role,cap,id,record),legal(c),
    ensures actual(role,cap,record,c)==simulate(role,cap,c),
{ exact(role,cap,id,record); }

/// Count every possible canonical status, including a successful empty result.
pub proof fn empty_response(cap:u32,id:Seq<u8>,status:u8,c:Cut)
    requires 0<cap<=offer::MAX_APPLICATION,id.len()==8,status<=3,legal(c),
    ensures ({
        let record=seq![2u8]+id+seq![status];
        admitted(Role::Response,cap,id,record) &&
            actual(Role::Response,cap,record,c)==simulate(Role::Response,cap,c)
    }),
{
    let record=seq![2u8]+id+seq![status];
    assert forall|i:int| 0<=i<8 implies #[trigger] record[i+1]==id[i] by {}
    every_deadline(Role::Response,cap,id,record,c);
}
pub proof fn empty_request(cap:u32,id:Seq<u8>,c:Cut)
    requires 0<cap<=offer::MAX_APPLICATION,id.len()==8,legal(c),
    ensures admitted(Role::Request,cap,id,seq![1u8]+id) &&
        actual(Role::Request,cap,seq![1u8]+id,c)==simulate(Role::Request,cap,c),
{ every_deadline(Role::Request,cap,id,seq![1u8]+id,c); }

/// Prefixes can choose subsequent addressed reads interactively, including
/// direction and cap. Recording an absent result and stopping are distinct.
pub struct Public {pub role:Role,pub cap:u32}
pub type History=Seq<Option<Seq<u8>>>;
pub type Policy=spec_fn(History)->Option<(nat,Cut)>;
pub open spec fn run(public:Seq<Public>,records:Seq<Seq<u8>>,policy:Policy,h:History,left:nat,observed:bool)->History
    decreases left,
{
    if left==0 {h} else {match policy(h) {
        Some((i,c)) if i<public.len() && legal(c)=>{
            let s=public[i as int];
            let v=if observed {actual(s.role,s.cap,records[i as int],c)}else{simulate(s.role,s.cap,c)};
            run(public,records,policy,h.push(v),(left-1) as nat,observed)
        },
        _=>h,
    }}
}
pub proof fn adaptive(public:Seq<Public>,records:Seq<Seq<u8>>,ids:Seq<Seq<u8>>,policy:Policy,h:History,left:nat)
    requires public.len()==records.len()==ids.len(),
        forall|i:int| 0<=i<public.len() ==> admitted((#[trigger] public[i]).role,public[i].cap,ids[i],records[i]),
    ensures run(public,records,policy,h,left,true)==run(public,records,policy,h,left,false),
    decreases left,
{
    if left>0 {
        if let Some((i,c))=policy(h) {
            if i<public.len() && legal(c) {
                let s=public[i as int];
                every_deadline(s.role,s.cap,ids[i as int],records[i as int],c);
                adaptive(public,records,ids,policy,h.push(simulate(s.role,s.cap,c)),(left-1) as nat);
            }
        }
    }
}
}
