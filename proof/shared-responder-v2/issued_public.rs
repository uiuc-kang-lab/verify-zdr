//! Host protocol writes from checked replies at the addressed game call.
use super::*;
use confined_boundary::effects;
use issued_inputs::Adapter;
use wire_origin::Relay;

verus! {
pub open spec fn body(a:AnswerView)->Option<Seq<u8>> {
    match a {
        AnswerView::Ready(b)|AnswerView::First(b)|AnswerView::Protected(b)|AnswerView::External(b)
        |AnswerView::Cipher(b)|AnswerView::Receipt(b)=>Some(b),_=>None,
    }
}
pub open spec fn returned_frame(raw:Option<Reply>)->Option<Seq<u8>> {
    match raw {
        Some(Reply::Context(_,Issued::Ready(_,w)))|Some(Reply::Request(_,_,w))
        |Some(Reply::Response(_,_,w))|Some(Reply::Receipt(w))=>Some(w@),
        Some(Reply::First(p))|Some(Reply::Second(p,_))=>Some(p.frame@),
        _=>None,
    }
}
pub proof fn canonical(w:Seq<u8>)
    requires complete(w),
    ensures w==effects::frame(w.skip(4)),
{
    let h=w.take(4);
    assert(offer::word(h,0)==offer::word(w,0));
    offer::canonical_word(h,(w.len()-4) as u32);
    assert(h+w.skip(4) =~= w);
}
pub proof fn wire(e:Event,raw:Option<Reply>)
    ensures ({
        let d=interpret(e,raw).0;
        d!=AnswerView::Fault ==> returned_frame(raw)==match body(d) {Some(b)=>Some(effects::frame(b)),None=>None}
    }),
{
    if let Some(w)=returned_frame(raw) {
        if interpret(e,raw).0!=AnswerView::Fault {
            canonical(w);
        }
    }
}

pub proof fn history<G:RawPort,S:ProtectedSink>(relay:&Relay<Adapter<Replies<G,S>>>)
    requires relay.valid(),
    ensures ({
        let lower=relay.oracle().lower();
        let log=relay.log();let xs=lower.raw();
        &&& xs.len()==log.len() && effects(xs)==lower.private_log()
        &&& forall|i:int| 0<=i<log.len() ==> {
            let (at,arg,a)=log[i];let (e,raw)=#[trigger] xs[i];
            &&& e.port==at.channel && e.address==issued_inputs::replica(at) && e.value==issued_inputs::tuple(arg)
            &&& view(a)==interpret(e,raw).0
            &&& a is Fault ==> i==log.len()-1
            &&& !(a is Fault) ==> returned_frame(raw)==match body(view(a)) {Some(b)=>Some(effects::frame(b)),None=>None}
        }
    }),
{
    relay.resources();
    issued_inputs::resources(relay);
    let lower=relay.oracle().lower();let log=relay.log();let xs=lower.raw();
    let calls=wire_origin::charged(log);let (epochs,attempts)=relay.limits();
    let counts=issued_inputs::query_counts(calls,epochs,attempts);
    assert forall|i:int| 0<=i<log.len() implies ({
        let (at,arg,a)=log[i];let (e,raw)=#[trigger] xs[i];
        &&& e.port==at.channel && e.address==issued_inputs::replica(at) && e.value==issued_inputs::tuple(arg)
        &&& view(a)==interpret(e,raw).0
        &&& a is Fault ==> i==log.len()-1
        &&& !(a is Fault) ==> returned_frame(raw)==match body(view(a)) {Some(b)=>Some(effects::frame(b)),None=>None}
    }) by {
        assert(issued_inputs::represents(lower.events()[i],log[i],counts));
        wire(xs[i].0,xs[i].1);
    }
}

// The external second flight uses Pending's one-use writer and flush gate.
// All other wire outputs use the original service's header, body and flush.
pub fn write<I:effects::Io>(answer:Answer,io:&mut I,maximum:usize)->(out:Option<Result<(),effects::Error>>)
    ensures final(io).received()==old(io).received(),
        out.is_some()==(body(view(answer)).is_some() && !(answer is External)),
        match out {
            None=>final(io).observed()==old(io).observed(),
            Some(r)=>{
                let w=effects::frame(body(view(answer)).unwrap());
                &&& effects::extension(old(io).observed(),final(io).observed(),w)
                &&& r is Ok ==> final(io).observed()==old(io).observed()+w
            },
        },
{
    let bytes:&[u8]=match &answer {
        Answer::Ready(b)|Answer::Receipt(b)=>b.as_slice(),
        Answer::First(f)|Answer::Protected(f)=>&f[..],
        Answer::Cipher(b)=>b.as_slice(),
        _=>return None,
    };
    assert(bytes@ =~= body(view(answer)).unwrap());
    Some(effects::write_frame(io,bytes,maximum))
}
}
