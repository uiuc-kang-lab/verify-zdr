use confined_inference::{v3_wire as wire,tokenizer};
use vstd::prelude::*;

verus! {
pub open spec fn tokens(response:Seq<u8>) -> Seq<u32> {
    seq![wire::word_at(response,8),wire::word_at(response,12)].take(wire::word_at(response,4) as int)
}

// Private text exists exactly when both the wire parser and tokenizer accept.
pub open spec fn text(response:Seq<u8>) -> Option<Seq<u8>> {
    if !wire::decodable_reply(response) { None }
    else { match tokenizer::decode_model(tokens(response),true,1024) {
        Ok(bytes)=>Some(bytes), Err(_)=>None,
    } }
}

// Bind the smaller production buffer to the original private functionality.
pub proof fn enrolled_delivery(response:Seq<u8>)
    requires crate::answer_length::table_bound(),crate::answer_length::complete_table(),
        wire::decodable_reply(response),
    ensures tokenizer::decode_model(tokens(response),true,wire::DELIVERY_CAPACITY as nat)
        ==tokenizer::decode_model(tokens(response),true,1024),
{
    crate::answer_length::equal_capacity(tokens(response),wire::DELIVERY_CAPACITY as nat,1024);
}

pub proof fn answer_presence(response:Seq<u8>)
    requires crate::answer_length::table_bound(),crate::answer_length::complete_table(),
    ensures text(response).is_some()==wire::addressed_answer(response),
        text(response) matches Some(body) ==> body.len()<=wire::DELIVERY_CAPACITY,
{
    if wire::decodable_reply(response) {
        let ids=tokens(response);
        crate::answer_length::delivery(ids,1024);
        reveal_with_fuel(crate::answer_length::valid_ids,3);
        if let Ok(body)=tokenizer::decode_model(ids,true,1024) {
            crate::answer_length::decoded(ids,1024,body);
        }
    }
}

pub open spec fn supported_capacity(n:usize)->bool {
    n==1024 || (n==wire::DELIVERY_CAPACITY && crate::answer_length::table_bound()
        && crate::answer_length::complete_table())
}

pub fn client_text<const N:usize>(response:&[u8;wire::RESPONSE_BYTES],output:&mut [u8;N]) -> (r:Option<usize>)
    requires supported_capacity(N),
    ensures r.is_some()==text(response@).is_some(),
        crate::answer_length::table_bound() && crate::answer_length::complete_table() ==> (
            r.is_some()==wire::addressed_answer(response@) && (r matches Some(n) ==> n<=256)
        ),
        r matches Some(n) ==> n<=N && n<=1024 && text(response@)==Some(final(output)@.take(n as int)),
{
    let reply = wire::decode_for_delivery(response,&mut [0;2],output);
    proof {
        if crate::answer_length::table_bound() && crate::answer_length::complete_table() {
            answer_presence(response@);
            if wire::decodable_reply(response@) { enrolled_delivery(response@); }
        }
    }
    match reply.disposition { wire::ReplyDisposition::Answer => Some(reply.len), _ => None }
}

// The only reference escaping this entry point covers successfully decoded
// bytes. A successful zero-length answer keeps a distinct Some(empty) value.
pub fn open_record<'a,const N:usize>(record:&[u8],scratch:&'a mut [u8;N])->(out:Option<&'a [u8]>)
    requires supported_capacity(N),
    ensures (match out {Some(b)=>Some(b@),None=>None})==text(record@),
{
    if record.len()!=wire::RESPONSE_BYTES {return None;}
    let mut fixed=[0u8;wire::RESPONSE_BYTES];
    fixed.copy_from_slice(record);
    let n=client_text(&fixed,scratch)?;
    Some(vstd::slice::slice_subrange(scratch,0,n))
}
// After the protected recipient has a complete immutable answer, only its
// unread suffix is needed. None denotes EOF; a zero demand is an empty read.
pub open spec fn sealed_piece(body:Seq<u8>,cap:nat)->(Seq<u8>,Option<Seq<u8>>) {
    let n=if cap<body.len() {cap} else {body.len()};
    (body.skip(n as int),if cap>0 && body.len()==0 {None} else {Some(body.take(n as int))})
}
pub fn read_sealed<'a>(remaining:&mut &'a [u8],cap:usize)->(out:Option<&'a [u8]>)
    ensures ({
        let piece=sealed_piece((*old(remaining))@,cap as nat);
        &&& (*final(remaining))@==piece.0
        &&& (match out {Some(b)=>Some(b@),None=>None})==piece.1
    }),
{
    let bytes=*remaining;
    let n=if cap<bytes.len() {cap} else {bytes.len()};
    *remaining=vstd::slice::slice_subrange(bytes,n,bytes.len());
    if cap>0 && bytes.len()==0 {None} else {Some(vstd::slice::slice_subrange(bytes,0,n))}
}
// At entry to each write attempt, sent is the accepted prefix. 'cost'
// starts at the decoder return PC and includes each userspace syscall
// instruction through exit_group. Only observed syscall returns advance it.
pub struct SidecarWriter {pub sent:nat,pub exit:Option<int>,pub cost:nat}
pub open spec fn sidecar_step(s:SidecarWriter,length:nat,status:int,returned:int)->SidecarWriter {
    let remaining=(length-s.sent) as nat;
    if s.exit.is_some() {s}
    else if returned==remaining {SidecarWriter{sent:length,exit:Some(status),cost:s.cost+8}}
    else if returned== -4 {SidecarWriter{cost:s.cost+7,..s}}
    else if returned<=0 {SidecarWriter{exit:Some(74),cost:s.cost+12,..s}}
    else if returned>remaining {SidecarWriter{exit:Some(74),cost:s.cost+14,..s}}
    else {SidecarWriter{sent:s.sent+returned as nat,cost:s.cost+14,..s}}
}
pub open spec fn sidecar_writer(length:nat,status:int,replies:Seq<int>)->SidecarWriter decreases replies.len() {
    if replies.len()==0 {SidecarWriter{sent:0,exit:None,cost:13}}
    else {sidecar_step(sidecar_writer(length,status,replies.drop_last()),length,status,replies.last())}
}

// Every retry before the ordinary final transfer was either interrupted
// or made positive partial progress. Their sum is the final cursor offset.
pub open spec fn retry_prefix(length:nat,r:Seq<int>)->bool decreases r.len() {
    if r.len()==0 {true} else {
        let before=sidecar_writer(length,0,r.drop_last());
        retry_prefix(length,r.drop_last()) &&
            (r.last()== -4 || 0<r.last()<length-before.sent)
    }
}
pub open spec fn interrupts(r:Seq<int>)->nat decreases r.len() {
    if r.len()==0 {0} else {interrupts(r.drop_last()) + if r.last()== -4 {1nat} else {0nat}}
}
pub open spec fn short_bytes(r:Seq<int>)->nat decreases r.len() {
    if r.len()==0 {0} else {short_bytes(r.drop_last()) + if r.last()>0 {r.last() as nat} else {0nat}}
}
pub proof fn sidecar_terminal(length:nat,status:int,s:SidecarWriter,n:int)
    requires s.exit.is_none(),s.sent<=length,
    ensures ({
        let next=sidecar_step(s,length,status,n);
        let remaining=length-s.sent;
        &&& s.sent<=next.sent<=length
        &&& next.sent==s.sent+(if 0<n<=remaining {n as nat} else {0nat})
        &&& n!= -4 && n!=remaining && (n<=0 || n>remaining) ==> next.exit==Some(74)
            && next.cost==s.cost+(if n<=0 {12nat} else {14nat})
        &&& next.exit.is_some() ==> forall|later:int| #[trigger] sidecar_step(next,length,status,later)==next
    })
{}
pub proof fn sidecar_retry_cost(length:nat,status:int,r:Seq<int>)
    requires retry_prefix(length,r),
    ensures ({
        let s=sidecar_writer(length,status,r);
        &&& s==sidecar_writer(length,0,r) && s.sent<=length && s.sent==short_bytes(r) && s.exit.is_none()
        &&& interrupts(r)<=r.len() && s.cost==13+7*interrupts(r)+14*(r.len()-interrupts(r))
        &&& sidecar_writer(length,status,r.push((length-s.sent) as int)).cost==s.cost+8
        &&& sidecar_writer(length,status,r.push((length-s.sent) as int)).exit==Some(status)
        &&& sidecar_writer(length,status,r.push((length-s.sent) as int)).sent==length
    }), decreases r.len(),
{
    if r.len()>0 {sidecar_retry_cost(length,status,r.drop_last());}
    let s=sidecar_writer(length,status,r);
    let extended=r.push((length-s.sent) as int);
    assert(extended.drop_last() =~= r);
}
pub proof fn sidecar_decoded_cost(record:Seq<u8>,r:Seq<int>)
    requires crate::answer_length::table_bound(),crate::answer_length::complete_table(),
        retry_prefix(text(record).unwrap_or(Seq::<u8>::empty()).len(),r),
    ensures ({
        let answer=text(record); let bytes=answer.unwrap_or(Seq::<u8>::empty());
        let status=if answer.is_some() {0int} else {65int};
        let s=sidecar_writer(bytes.len(),status,r);
        let done=sidecar_step(s,bytes.len(),status,(bytes.len()-s.sent) as int);
        &&& bytes.len()<=wire::DELIVERY_CAPACITY && done.sent==bytes.len() && done.exit==Some(status)
        &&& done.cost==21+7*interrupts(r)+14*(r.len()-interrupts(r))
    })
{
    answer_presence(record);
    let answer=text(record);
    sidecar_retry_cost(answer.unwrap_or(Seq::<u8>::empty()).len(),if answer.is_some() {0int} else {65int},r);
}

}
