// The obligation is checked immediately before the corresponding blocking operation.
use confined_boundary::effects::{Error,extension,frame,frame_read};
use crate::offer;

verus! {
pub enum WriteSite { Header, Payload, Flush }

proof fn at_write_site(base:Seq<u8>, payload:Seq<u8>, before:Seq<u8>, operand:Seq<u8>,
    site:WriteSite, rule:spec_fn(Seq<u8>)->bool)
    requires payload.len()<=u32::MAX,
        forall|k:int| 0<=k<=frame(payload).len() ==> #[trigger] rule(base+frame(payload).take(k)),
        match site {
            WriteSite::Header=>before==base && operand==offer::word_bytes(payload.len() as u32),
            WriteSite::Payload=>before==base+offer::word_bytes(payload.len() as u32) && operand==payload,
            WriteSite::Flush=>before==base+frame(payload) && operand.len()==0,
        },
    ensures forall|k:int| 0<=k<=operand.len() ==> #[trigger] rule(before+operand.take(k)),
{
    assert forall|k:int| 0<=k<=operand.len() implies #[trigger] rule(before+operand.take(k)) by {
        let n = match site { WriteSite::Header=>k, WriteSite::Payload=>4+k, WriteSite::Flush=>frame(payload).len() as int };
        assert(before+operand.take(k) =~= base+frame(payload).take(n));
    }
}

// FRAMED_READER

// FRAMED_WRITER

proof fn issue_write_rule<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    cut:IssueCut, deployment:&[[u8;32];4], pi:Seq<u8>,po:Seq<u8>,ins:Seq<u8>,
    before:Seq<u8>,payload:Seq<u8>)
    requires match cut {
        IssueCut::Offered(a)=>issued_for::<P,S>(a,deployment) && before==po && payload==a.offer,
        IssueCut::Reply(a,f,s)=>issued_for::<P,S>(a,deployment) && f.len()==48 && s.len()==48
            && ins==pi+frame(a.nonce@)+frame(f) && before==po+frame(a.offer) && payload==s,
        _=>false,
    },
    ensures forall|k:int| 0<=k<=frame(payload).len() ==>
        #[trigger] cut_bytes::<P,S>(cut,deployment,pi,ins,po,before+frame(payload).take(k)),
{
    assert forall|k:int| 0<=k<=frame(payload).len() implies
        #[trigger] cut_bytes::<P,S>(cut,deployment,pi,ins,po,before+frame(payload).take(k)) by {
        assert(extension(before,before+frame(payload).take(k),frame(payload)));
    }
}
}
verus! {
// At a cut inside the generated reply's write, k counts bytes already
// committed by the current operand. Flush has no byte operand.
pub proof fn client_done_during_reply<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    w:Witness, a:Issue, deployment:&[[u8;32];4], first:Seq<u8>, second:Seq<u8>,
    consumed:Seq<u8>, prior_in:Seq<u8>, prior_out:Seq<u8>, site:WriteSite, k:int)
    requires w.document().len()<=16560, issued_for::<P,S>(a,deployment),
        first.len()==48 && second.len()==48,
        consumed==frame(a.nonce@)+frame(first),
        effects::prefix(consumed,frame(w.nonce()@)+frame(w.flights()[0])),
        match site { WriteSite::Header=>0<=k<=4, WriteSite::Payload=>0<=k<=48, WriteSite::Flush=>k==0 },
        ({
            let header=offer::word_bytes(48);
            let progress=match site {
                WriteSite::Header=>header.take(k),
                WriteSite::Payload=>header+second.take(k),
                WriteSite::Flush=>frame(second),
            };
            effects::prefix(frame(w.document())+frame(w.flights()[1]),frame(a.offer)+progress)
        }),
    ensures (site is Payload && k==48 || site is Flush)
        && a.offer==w.document() && a.nonce==w.nonce() && seq![first,second]==w.flights(),
{
    let header=offer::word_bytes(48);
    let n=match site { WriteSite::Header=>k,WriteSite::Payload=>4+k,WriteSite::Flush=>52int };
    let part=frame(second).take(n);
    match site {
        WriteSite::Header=>{assert(part =~= header.take(k));},
        WriteSite::Payload=>{assert(part =~= header+second.take(k));},
        WriteSite::Flush=>{assert(part =~= frame(second));},
    }
    let cut=IssueCut::Reply(a,first,second);
    let emitted=frame(a.offer)+part;
    assert(prior_out+emitted =~= (prior_out+frame(a.offer))+part);
    assert(prior_in+consumed =~= (prior_in+frame(a.nonce@))+frame(first));
    assert(extension(prior_out+frame(a.offer),prior_out+emitted,frame(second)));
    connected_origin::<P,S>(w,cut,deployment,prior_in,prior_out,consumed,emitted);
}
}

verus! {
use crate::frontier as fc;

// A returned peer read may force the outstanding kernel send to be completely
// accepted before that send has returned to the service.
pub proof fn outstanding_reply<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    w:Witness,a:Issue,deployment:&[[u8;32];4],first:Seq<u8>,second:Seq<u8>,
    log:Seq<fc::Event>,end:fc::Kernel,site:WriteSite,offset:nat)
    requires issued_for::<P,S>(a,deployment),w.document().len()<=16560,
        first.len()==48 && second.len()==48,fc::reachable(log,end),
        effects::prefix(frame(a.nonce@)+frame(first),frame(w.nonce()@)+frame(w.flights()[0])),
        ({
            let read=frame(w.document())+frame(w.flights()[1]);
            let full=frame(a.offer)+frame(second);
            &&& end.received==read.len()
            &&& read==full.take(end.received as int)
            &&& match site {
                WriteSite::Header=>offset<=4 && end.returned==frame(a.offer).len()+offset
                    && offset+end.pending.unwrap_or(0)<=4,
                WriteSite::Payload=>offset<=48 && end.returned==frame(a.offer).len()+4+offset
                    && offset+end.pending.unwrap_or(0)<=48,
                WriteSite::Flush=>end.returned==full.len() && end.pending.is_none(),
            }
        }),
    ensures (site is Payload || site is Flush) && a.offer==w.document() && a.nonce==w.nonce()
        && seq![first,second]==w.flights()
        && end.accepted==end.received==end.returned+end.pending.unwrap_or(0)
        && end.accepted==frame(a.offer).len()+52
        && forall|n:nat,next:fc::Kernel| #[trigger] fc::legal(end,fc::Event::SenderReturn(n),next)
            ==> end.pending==Some(n) && next.accepted==end.accepted,
{
    fc::sound(log,end);
    let read=frame(w.document())+frame(w.flights()[1]);
    let full=frame(a.offer)+frame(second);
    let k=match site {
        WriteSite::Header=>(end.accepted-frame(a.offer).len()) as int,
        WriteSite::Payload=>(end.accepted-frame(a.offer).len()-4) as int,
        WriteSite::Flush=>0int,
    };
    let part=match site {
        WriteSite::Header=>offer::word_bytes(48).take(k),
        WriteSite::Payload=>offer::word_bytes(48)+second.take(k),
        WriteSite::Flush=>frame(second),
    };
    assert(full.take(end.accepted as int) =~= frame(a.offer)+part);
    assert((frame(a.offer)+part).take(read.len() as int) =~= read);
    client_done_during_reply::<P,S>(w,a,deployment,first,second,frame(a.nonce@)+frame(first),
        Seq::empty(),Seq::empty(),site,k);
}
}
