//! Bind the optimized in-place token preparation and the ensuing Noise request write.
//! Genuine proceeds after local preparation. Cover also requires owner acceptance.
use crate::{direct_preparation::bound_request, isolated_qwen as qwen};
use confined_inference::{qwen3,v3_prompt,v3_wire};
use date_boundary::{client::{Established,PaddedAwaiting},composition::Transport,
    effects::{Error,Io},noise_nk::{Channel,Primitives}};
use vstd::prelude::*;

verus! {
// Relate the template interface of the exchange theorem to a complete private
// record. All 64 backing bytes, including inactive bytes, are arbitrary.
#[cfg(shared_record)]
fn prepare_record(template:&mut [u8;136], len:usize, body:&mut [u8;v3_wire::REQUEST_BYTES])
    ->(accepted:bool)
    requires qwen::tables(),
    ensures ({
        let text=if len<=64 {old(template)@.subrange(17,17+len as int)} else {Seq::empty()};
        &&& accepted==(len<=64 && vstd::utf8::valid_utf8(text))
        &&& accepted ==> qwen::request_for(text,final(body)@)
        &&& !accepted ==> forall|i:int| 0<=i<v3_wire::REQUEST_BYTES ==> #[trigger] final(body)@[i]==0
    }),
{
    let mut record=[0u8;65];
    record[0]=if len<=255 {len as u8} else {255};
    let mut i=0usize;
    while i<64
        invariant i<=64, record[0]==if len<=255 {len as u8} else {255u8},
            forall|j:int| 0<=j<i ==> #[trigger] record@[1+j]==template@[17+j],
        decreases 64-i,
    { record[1+i]=template[17+i]; i+=1; }
    proof {
        if len<=64 {
            let n=len as int;
            assert forall|j:int| 0<=j<n implies #[trigger] record@.subrange(1,1+n)[j]
                == template@.subrange(17,17+n)[j] by { assert(record@[1+j]==template@[17+j]); }
            assert(record@.subrange(1,1+len as int) =~= template@.subrange(17,17+len as int));
        }
    }
    let mut ids=[0;v3_prompt::PREFILL_SLOTS];
    let accepted=confined_inference::canonical_record::prepare(&record,body,template,&mut ids);
    proof {
        if crate::preloaded_candidate::admitted_input(record@) {
            crate::preloaded_candidate::admitted(record@,body@);
        }
    }
    accepted
}

pub fn send_read<P:Primitives,I:Io>(session:Established<Channel<P>>,io:&mut I,
    id:&[u8;8],template:&mut [u8;136],len:usize,owner_accepts:bool,original:&mut[u8],scratch:&mut[u8],wire:&mut[u8],
    Ghost(peer):Ghost<Channel<P>>)
    ->(out:Option<Result<PaddedAwaiting<P>,Error>>)
    requires session.valid(),qwen::tables(),
    ensures out.is_some()==(owner_accepts && len<=64 && vstd::utf8::valid_utf8(old(template)@.subrange(17,17+len as int))),
        final(io).received()==old(io).received(),
        out.is_none() || out==Some(Err(Error::Protocol)) ==> final(io).observed()==old(io).observed(),
        out==Some(Err(Error::Io)) ==> date_boundary::effects::extension(
            old(io).observed(),final(io).observed(),final(wire)@),
        out matches Some(Ok(next)) ==> ({
            let plain=date_boundary::operations::request_plain(next.request_record(),session.approval().max_request);
            let cipher=P::seal_model(session.transport().send_key(),0,Seq::empty(),plain);
            &&& bound_request(next,(session.transport().session(),session.transport().transcript()),id@,old(template)@.subrange(17,17+len as int))
            &&& final(wire)@==date_boundary::effects::frame(cipher)
            &&& final(io).observed()==old(io).observed()+final(wire)@
            &&& final(wire).len()==session.approval().max_request+33
            &&& next.transport().receive_key()==session.transport().receive_key()
            &&& !next.transport().failed() && next.transport().receive_used()==session.transport().receive_used()
            &&& next.approval()==session.approval()
            &&& crate::peer_response_keys::paired(session.transport(),peer) &&
                peer.endpoint()==date_boundary::handshake::Endpoint::Server && !peer.failed() && !peer.receive_used() &&
                session.approval().max_request==v3_wire::REQUEST_BYTES as u32 ==> ({
                    let cap=v3_wire::REQUEST_BYTES as u32;
                    &&& next.transport().receive_key()==peer.send_key()
                    &&& crate::direct_preparation::enrolled_frame(peer,next,(peer.session(),peer.transcript()),
                        id@,old(template)@.subrange(17,17+len as int),peer.receive_key(),final(wire)@,
                        cap,33+cap as nat,13+cap as nat,9+cap as nat)
                })
        }),
{
    let mut body=[0;v3_wire::REQUEST_BYTES];
    #[cfg(shared_record)]
    {
        let admitted=prepare_record(template,len,&mut body);
        if !(admitted & owner_accepts) {return None;}
    }
    #[cfg(not(shared_record))]
    {
        let ghost user=if len<=64 {old(template)@.subrange(17,17+len as int)} else {Seq::empty()};
        let mut ids=[0;v3_prompt::PREFILL_SLOTS];
        let encoded=v3_prompt::prepare_padded_read(template,len,&mut ids);
        if !owner_accepts {return None;}
        proof { if len<=64 && vstd::utf8::valid_utf8(user) {crate::prompt_admission::bounded_prompt(user);} }
        let used=encoded.ok()?;
        v3_wire::encode_request(&ids,used as u32,&mut body);
        proof {
            let words=Seq::new(used as nat,|i:int| v3_wire::word_at(body@,8+4*i));
            assert(words =~= ids@.take(used as int));
            if crate::prompt_admission::tables() {
                crate::prompt_admission::accepted(user,words);
                assert forall|j:int| 0<=j<v3_prompt::PREFILL_SLOTS implies {
                    let id=#[trigger] v3_wire::word_at(body@,8+4*j);
                    id<qwen3::VOCAB && (j>=used ==> id==0)
                } by {
                    assert(v3_wire::word_at(body@,8+4*j)==ids@[j]);
                    if j<used {assert(words[j]==ids@[j]);}
                    else {assert(ids@.skip(used as int)[j-used] == ids@[j]);}
                }
            }
        }
    }
    let out=session.send_framed_request(io,id,&body,original,scratch,wire);
    proof {
        if let Ok(next)=&out {
            assert(next.request_record().skip(9) =~= body@);
            assert(next.request_record().len()==9+body.len());
        }
    }
    Some(out)
}
}
