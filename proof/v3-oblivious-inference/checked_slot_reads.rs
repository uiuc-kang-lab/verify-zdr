//! Incremental stdout delivery from the one protected direct-slot decoder.
//! The enrolled open CLI parses and detokenizes before write_all. An accepted
//! write prefix may be consumed before process success or failure is known.
use crate::{checked_slot_decoder as checked, immutable_checkpoint_handoff as file,
    isolated_qwen as qwen,joined_slot_handoff as slot,mailbox_pipe as fifo,sealed_reader};
use slot::owner;
use confined_inference::decoder::bf16_weights;
use vstd::prelude::*;

verus! {

pub enum Op {
    Control(slot::Cut), Publish(nat), LastWriterClosed,
    Probe(fifo::Probe,fifo::Return), Other,
}
pub struct Tick<H> {pub metadata:Option<H>,pub op:Op}
pub struct State<H> {
    pub cuts:Seq<slot::Cut>, pub published:nat, pub closed:bool,
    pub seen:Seq<u8>,pub history:fifo::History<Option<H>>,
}
pub open spec fn body(f:Option<Seq<u8>>)->Seq<u8> {
    match qwen::render(f) {Some(b)=>b,None=>Seq::empty()}
}
pub open spec fn bytes(r:Option<fifo::Reply>)->Seq<u8> {
    match r {Some(fifo::Reply::Bytes(b))=>b,_=>Seq::empty()}
}
pub open spec fn public_rows<H>(h:fifo::History<Option<H>>)->Seq<H> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let p=public_rows(h.drop_last());
        match h.last().0 {Some(m)=>p.push(m),None=>p}
    }
}
pub open spec fn public_events<H>(ticks:Seq<Tick<H>>)->Seq<H> decreases ticks.len() {
    if ticks.len()==0 {Seq::empty()} else {
        let p=public_events(ticks.drop_last());
        match ticks.last().metadata {Some(m)=>p.push(m),None=>p}
    }
}
pub open spec fn collected<H>(h:fifo::History<H>)->Seq<u8> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {collected(h.drop_last())+bytes(h.last().1)}
}

// A row receives only the prefix already copied to the kernel at its sampling
// cut. Short reads, FIONREAD, poll, EOF, would-block, pending and errors use
// the existing pipe semantics. H carries the original visible metadata at
// any cut, including timings, process results and unrelated observations.
// An invisible internal action has no metadata and generates no empty row.
pub open spec fn observe<H>(s:State<H>,m:Option<H>,q:fifo::Probe,r:fifo::Return,b:Seq<u8>)->fifo::Row<Option<H>> {
    let available=b.take(s.published as int);
    fifo::row(fifo::Step {metadata:m,result:r,
        pipe:fifo::Snapshot{owner:Seq::empty(),appended:true,closed:s.closed}},
        s.seen.len(),available,q)
}
pub open spec fn next<H>(s:State<H>,t:Tick<H>,f:Option<Seq<u8>>)->State<H> {
    let b=body(f);
    let row=match t.op {
        Op::Probe(q,r)=>observe(s,t.metadata,q,r,b),_ => (t.metadata,None),
    };
    let add=match t.op {
        Op::Publish(n) if !s.closed && slot::run(s.cuts,f).input.is_some()
            && s.published+n<=b.len()=>n,_=>0nat,
    };
    State {cuts:match t.op {Op::Control(c)=>s.cuts.push(c),_=>s.cuts},
        closed:s.closed || t.op is LastWriterClosed,published:s.published+add,
        seen:s.seen+bytes(row.1),history:if row.0.is_some() || row.1.is_some() {s.history.push(row)} else {s.history}}
}
pub open spec fn run<H>(ticks:Seq<Tick<H>>,f:Option<Seq<u8>>)->State<H> decreases ticks.len() {
    if ticks.len()==0 {State {cuts:Seq::empty(),published:0,closed:false,seen:Seq::empty(),history:Seq::empty()}}
    else {next(run(ticks.drop_last(),f),ticks.last(),f)}
}
// Slot authorization depends on record presence. Token contents only affect
// the rendered bytes supplied to the recipient.
proof fn same_slot_shape(cuts:Seq<slot::Cut>,left:Seq<u8>,right:Seq<u8>)
    ensures ({
        let a=slot::run(cuts,Some(left));
        let b=slot::run(cuts,Some(right));
        &&& a.phase==b.phase && a.consumer_open==b.consumer_open
        &&& a.slot.is_some()==b.slot.is_some() && a.input.is_some()==b.input.is_some()
    }),
    decreases cuts.len()
{
    if cuts.len()>0 {same_slot_shape(cuts.drop_last(),left,right);}
}

pub proof fn same_body_reads<H>(ticks:Seq<Tick<H>>,left:Option<Seq<u8>>,right:Option<Seq<u8>>)
    requires body(left)==body(right),
    ensures run(ticks,left)==run(ticks,right),
    decreases ticks.len()
{
    if ticks.len()>0 {
        let p=ticks.drop_last();
        same_body_reads(p,left,right);
        let a=run(p,left);
        if body(left).len()>0 {
            assert(left.is_some() && right.is_some());
            same_slot_shape(a.cuts,left.unwrap(),right.unwrap());
        }
        if let Op::Probe(q,r)=ticks.last().op {
            assert(observe(a,ticks.last().metadata,q,r,body(left))==
                observe(a,ticks.last().metadata,q,r,body(right)));
        }
    }
}

proof fn fragment<H>(s:State<H>,m:Option<H>,q:fifo::Probe,r:fifo::Return,b:Seq<u8>)
    requires s.seen==b.take(s.seen.len() as int),s.seen.len()<=s.published<=b.len(),
    ensures ({
        let part=bytes(observe(s,m,q,r,b).1);
        &&& s.seen.len()+part.len()<=s.published
        &&& s.seen+part==b.take((s.seen.len()+part.len()) as int)
    }),
{
    let row=observe(s,m,q,r,b);
    let part=bytes(row.1);
    if let fifo::Return::Ordinary(limit)=r {
        if let fifo::Probe::Read(n)=q {
            let cap=if limit<n {limit} else {n};
            let end=if s.seen.len()+cap<s.published {s.seen.len()+cap} else {s.published};
            if cap==0 || s.published>s.seen.len() {
                assert(part =~= b.subrange(s.seen.len() as int,end as int));
            }
        }
    }
    assert(s.seen+part =~= b.take((s.seen.len()+part.len()) as int));
}
pub proof fn stopped_reads<H>(ticks:Seq<Tick<H>>,f:Option<Seq<u8>>)
    ensures ({
        let s=run(ticks,f);
        &&& s.history.len()<=ticks.len() && collected(s.history)==s.seen
        &&& public_rows(s.history)==public_events(ticks)
        &&& s.seen==body(f).take(s.seen.len() as int) && s.seen.len()<=s.published<=body(f).len()
        &&& s.published>0 ==> slot::run(s.cuts,f).input==f && f.is_some() && qwen::render(f).is_some()
    }),
    decreases ticks.len()
{
    if ticks.len()>0 {
        let p=ticks.drop_last();let t=ticks.last();let s=run(p,f);
        stopped_reads(p,f);
        slot::stopped(s.cuts,f);
        let end=run(ticks,f);
        if end.history!=s.history {assert(end.history.drop_last() =~= s.history);}
        if let Op::Probe(q,r)=t.op {fragment(s,t.metadata,q,r,body(f));}
        if let Op::Control(c)=t.op {
            assert(s.cuts.push(c).drop_last() =~= s.cuts);
        }
    }
}

// A joint observer remembers any qualified receipt marker and its own
// nonempty read or positive FIONREAD reply. A marker and reply in the same
// row count as simultaneous. No payload or count enters the host projection.
pub open spec fn positive_reply(r:Option<fifo::Reply>)->bool {
    match r {Some(fifo::Reply::Count(n))=>n>0,Some(fifo::Reply::Bytes(b))=>b.len()>0,_=>false}
}
pub open spec fn marked<H>(h:fifo::History<Option<H>>,receipt:spec_fn(Option<H>)->bool)->bool
    decreases h.len(),
{
    h.len()>0 && (receipt(h.last().0) || marked(h.drop_last(),receipt))
}
pub open spec fn early_output<H>(h:fifo::History<Option<H>>,receipt:spec_fn(Option<H>)->bool)->bool
    decreases h.len(),
{
    h.len()>0 && (early_output(h.drop_last(),receipt) ||
        (positive_reply(h.last().1) && !marked(h,receipt)))
}

pub proof fn receipt_before_output<H>(ticks:Seq<Tick<H>>,f:Option<Seq<u8>>,receipt:spec_fn(Option<H>)->bool)
    requires !receipt(None),
        forall|i:int| 0<=i<ticks.len() &&
            ticks[i].op==Op::Control(slot::Cut::Receipt{qualified:true,bit:true})
            ==> #[trigger] receipt(ticks[i].metadata),
    ensures ({
        let s=run(ticks,f);
        &&& !early_output(s.history,receipt)
        &&& s.cuts.contains(slot::Cut::Receipt{qualified:true,bit:true}) ==> marked(s.history,receipt)
    }),
    decreases ticks.len(),
{
    if ticks.len()>0 {
        let p=ticks.drop_last();
        let t=ticks.last();
        let s=run(p,f);
        let end=run(ticks,f);
        let qualified=slot::Cut::Receipt{qualified:true,bit:true};
        receipt_before_output(p,f,receipt);
        stopped_reads(p,f);
        slot::stopped(s.cuts,f);
        if t.op==Op::Control(qualified) {assert(receipt(ticks[ticks.len() as int-1].metadata));}
        if let Op::Control(c)=t.op {
            if s.cuts.push(c).contains(qualified) && c!=qualified {
                let i=choose|i:int| 0<=i<s.cuts.push(c).len() && s.cuts.push(c)[i]==qualified;
                assert(i<s.cuts.len() && s.cuts[i]==qualified);
                assert(s.cuts.contains(qualified));
            }
        }
        if end.history!=s.history {
            assert(end.history.drop_last() =~= s.history);
            if let Op::Probe(q,r)=t.op {
                if positive_reply(observe(s,t.metadata,q,r,body(f)).1) {
                    assert(s.published>0);
                }
            }
        }
    }
}

// An empty accepted decode and a parse rejection can have different process
// status, stderr and clocks. These are retained in metadata when observed.
// On matched original metadata, probe returns and final-writer closure, the
// empty pipe gives the same entire history even if the private cuts differ.
pub open spec fn probe_call(op:Op)->Option<(fifo::Probe,fifo::Return)> {
    match op {Op::Probe(q,r)=>Some((q,r)),_=>None}
}
pub open spec fn matching_probes<H>(a:Seq<Tick<H>>,b:Seq<Tick<H>>)->bool decreases a.len() {
    a.len()==b.len() && (a.len()==0 || {
        let x=a.last();let y=b.last();
        &&& x.metadata==y.metadata && probe_call(x.op)==probe_call(y.op)
        &&& (x.op is LastWriterClosed)==(y.op is LastWriterClosed)
        &&& matching_probes(a.drop_last(),b.drop_last())
    })
}
pub proof fn empty_or_rejected<H>(a:Seq<Tick<H>>,b:Seq<Tick<H>>,empty:Seq<u8>,refused:Seq<u8>)
    requires sealed_reader::text(empty)==Some(Seq::empty()),sealed_reader::text(refused).is_none(),
        matching_probes(a,b),
    ensures run(a,Some(empty)).history==run(b,Some(refused)).history &&
        run(a,Some(empty)).closed==run(b,Some(refused)).closed,
    decreases a.len()
{
    if a.len()>0 {
        let p=a.drop_last();let q=b.drop_last();
        empty_or_rejected(p,q,empty,refused);
        stopped_reads(p,Some(empty));stopped_reads(q,Some(refused));
        match (a.last().op,b.last().op) {
            (Op::Probe(_, _),Op::Probe(_, _))=>{},
            (Op::Probe(_, _),_) | (_,Op::Probe(_, _))=>{},
            _=>{},
        }
    }
}

// The actual prefix, even when the decoder has not returned successfully,
// is a prefix of the preselected evaluator output, or two different
// checkpoint byte strings have the checked digest. A zero-byte prefix is
// unconditional and reveals no semantic presence field.
pub proof fn checked_prefix<H,D>(image:Seq<u8>,selected:Seq<u8>,hash_rows:Seq<file::Reply>,
    load_rows:Seq<file::Reply>,mode:file::Mode,digest:spec_fn(Seq<u8>)->D,
    before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,ticks:Seq<Tick<H>>,
    user:Seq<u8>,stop:bool)
    requires file::faithful(image,hash_rows,file::Mode::HashBySize),file::faithful(image,load_rows,mode),
        file::pass(hash_rows,file::Mode::HashBySize,image.len()).phase is Done,
        file::pass(load_rows,mode,image.len()).phase is Done,
        digest(file::pass(hash_rows,file::Mode::HashBySize,image.len()).bytes)==digest(selected),
        q>=0,owner::run(before).bit.is_none(),
        checked::worker_binding(before,bf16_weights(file::pass(load_rows,mode,image.len()).bytes),user,stop),
        ({
            let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
            checked::decoder_returns(run(ticks,f).cuts,f)
        }),
    ensures ({
        let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
        let s=run(ticks,f);
        let input=qwen::evaluator(bf16_weights(image))(user,stop);
        let ideal=qwen::evaluator(bf16_weights(selected))(user,stop);
        let delivered=collected(s.history);
        &&& delivered.len()>0 ==> ticket && user.len()<=64 && s.published>0 &&
            slot::run(s.cuts,f).takes==1 && sealed_reader::text(input).is_some() &&
            delivered.is_prefix_of(sealed_reader::text(input).unwrap())
        &&& !delivered.is_prefix_of(body(Some(ideal))) ==> image!=selected && digest(image)==digest(selected)
        &&& checked::completed(s.cuts,f) ==> slot::run(s.cuts,f).decoded==sealed_reader::text(input)
        &&& (sealed_reader::text(input).is_none() || sealed_reader::text(input)==Some(Seq::empty()))
            ==> delivered.len()==0
    })
{
    let f=owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true);
    let s=run(ticks,f);
    stopped_reads(ticks,f);
    slot::stopped(s.cuts,f);
    checked::stopped_qwen(image,selected,hash_rows,load_rows,mode,digest,before,q,ticket,later,s.cuts,user,stop);
    let b=body(f);
    assert(s.seen.is_prefix_of(b));
    if s.seen.len()==0 {assert(s.seen =~= Seq::<u8>::empty());}
}

// From a genuine take with text, explicit pending or failed consumer state
// coexists with a nonempty observed prefix. Failure cannot erase queued data.
pub proof fn prefix_then_failure<H>(s:State<H>,f:Option<Seq<u8>>,n:nat,m:H)
    requires slot::run(s.cuts,f).input.is_some(),slot::run(s.cuts,f).consumer_open,
        s.seen.len()==0,s.published==0,!s.closed,0<n<body(f).len(),
    ensures ({
        let publish=next(s,Tick{metadata:Some(m),op:Op::Publish(n)},f);
        let probe=next(publish,Tick{metadata:Some(m),op:Op::Probe(fifo::Probe::Read(n),fifo::Return::Ordinary(n))},f);
        let fail=next(probe,Tick{metadata:Some(m),op:Op::Control(slot::Cut::ConsumerFailed)},f);
        let close=next(fail,Tick{metadata:Some(m),op:Op::LastWriterClosed},f);
        let eof=next(close,Tick{metadata:Some(m),op:Op::Probe(fifo::Probe::Read(1),fifo::Return::Ordinary(1))},f);
        &&& probe.seen==body(f).take(n as int) && eof.seen==probe.seen
        &&& slot::run(probe.cuts,f).decoded.is_none() && slot::run(eof.cuts,f).decoded.is_none()
        &&& eof.history.last().1==Some(fifo::Reply::Eof)
    })
{
    slot::stopped(s.cuts,f);
    assert(s.seen =~= Seq::<u8>::empty());
    assert(body(f).take(n as int).subrange(0,n as int) =~= body(f).take(n as int));
    assert(s.cuts.push(slot::Cut::ConsumerFailed).drop_last() =~= s.cuts);
}

} // verus!

verus! {
// A completed syscall return and the pipe copy are distinct observer cuts.
// This single-writer projection assumes a successful return reports the
// copied width and an error return reports no transfer. Process termination
// while the syscall is outstanding can leave accepted bytes in the pipe.
pub enum SidecarEvent {
    Enter, Copy(nat), Returned(int), Abandon, FinalClose,
    Probe(fifo::Probe,fifo::Return), Other,
}
pub struct SidecarTrace<H> {
    pub ticks:Seq<Tick<H>>, pub replies:Seq<int>, pub outstanding:bool,
    pub copied:nat, pub abandoned:bool,
}
pub open spec fn stream_status(f:Option<Seq<u8>>)->int {if qwen::render(f).is_some() {0} else {65}}
pub open spec fn sidecar_cursor<H>(s:SidecarTrace<H>,f:Option<Seq<u8>>)->sealed_reader::SidecarWriter {
    sealed_reader::sidecar_writer(body(f).len(),stream_status(f),s.replies)
}
pub open spec fn sidecar_consistent<H>(s:SidecarTrace<H>,f:Option<Seq<u8>>)->bool {
    let pipe=run(s.ticks,f);let cursor=sidecar_cursor(s,f);
    &&& pipe.published==cursor.sent+s.copied && pipe.published<=body(f).len()
    &&& !s.outstanding ==> s.copied==0
    &&& s.outstanding ==> cursor.exit.is_none()
    &&& body(f).len()>0 ==> slot::run(pipe.cuts,f).input.is_some()
}
pub open spec fn sidecar_permits<H>(s:SidecarTrace<H>,f:Option<Seq<u8>>,e:SidecarEvent)->bool {
    let cursor=sidecar_cursor(s,f);
    match e {
        SidecarEvent::Enter=>!s.abandoned && !s.outstanding && cursor.exit.is_none() && !run(s.ticks,f).closed,
        SidecarEvent::Copy(n)=>!s.abandoned && s.outstanding && s.copied==0 && n>0 &&
            !run(s.ticks,f).closed && cursor.sent+n<=body(f).len(),
        SidecarEvent::Returned(n)=>!s.abandoned && s.outstanding &&
            (if n>=0 {n==s.copied} else {s.copied==0}),
        SidecarEvent::FinalClose=>s.abandoned || cursor.exit.is_some(),
        _=>true,
    }
}
pub open spec fn sidecar_event<H>(s:SidecarTrace<H>,e:SidecarEvent,m:Option<H>)->SidecarTrace<H> {
    let op=match e {
        SidecarEvent::Copy(n)=>Op::Publish(n),SidecarEvent::Probe(q,r)=>Op::Probe(q,r),
        SidecarEvent::FinalClose=>Op::LastWriterClosed,_=>Op::Other,
    };
    let ticks=s.ticks.push(Tick{metadata:m,op});
    match e {
        SidecarEvent::Enter=>SidecarTrace{ticks,outstanding:true,..s},
        SidecarEvent::Copy(n)=>SidecarTrace{ticks,copied:n,..s},
        SidecarEvent::Returned(n)=>SidecarTrace{ticks,replies:s.replies.push(n),outstanding:false,copied:0,..s},
        SidecarEvent::Abandon=>SidecarTrace{ticks,abandoned:true,..s},
        _=>SidecarTrace{ticks,..s},
    }
}
pub proof fn sidecar_start<H>(ticks:Seq<Tick<H>>,f:Option<Seq<u8>>)
    requires run(ticks,f).published==0,!run(ticks,f).closed,
        body(f).len()>0 ==> slot::run(run(ticks,f).cuts,f).input.is_some(),
    ensures sidecar_consistent(SidecarTrace{ticks,replies:Seq::empty(),outstanding:false,copied:0,abandoned:false},f),
{}
pub proof fn sidecar_observed_step<H>(s:SidecarTrace<H>,f:Option<Seq<u8>>,e:SidecarEvent,m:Option<H>)
    requires sidecar_consistent(s,f),sidecar_permits(s,f,e),
    ensures ({
        let t=sidecar_event(s,e,m);let p=run(t.ticks,f);
        &&& sidecar_consistent(t,f)
        &&& collected(p.history)==body(f).take(p.seen.len() as int)
        &&& p.seen.len()<=sidecar_cursor(t,f).sent+t.copied
        &&& public_rows(p.history)==public_events(t.ticks)
        &&& e is Returned ==> p.published==run(s.ticks,f).published
        &&& s.abandoned ==> sidecar_cursor(t,f)==sidecar_cursor(s,f) && p.published==run(s.ticks,f).published
    })
{
    let t=sidecar_event(s,e,m);
    assert(t.ticks.drop_last() =~= s.ticks);
    if let SidecarEvent::Returned(n)=e {
        assert(t.replies.drop_last() =~= s.replies);
        sealed_reader::sidecar_terminal(body(f).len(),stream_status(f),sidecar_cursor(s,f),n);
    }
    stopped_reads(t.ticks,f);
}
pub open spec fn sidecar_history<H>(atomic:bool,start:SidecarTrace<H>,f:Option<Seq<u8>>,
    events:Seq<(SidecarEvent,Option<H>)>)->Option<SidecarTrace<H>> decreases events.len() {
    if events.len()==0 {Some(start)} else {
        let (e,m)=events.last();
        match sidecar_history(atomic,start,f,events.drop_last()) {
            Some(s) if sidecar_permits(s,f,e) &&
                (!atomic || (e matches SidecarEvent::Copy(n) ==> sidecar_cursor(s,f).sent+n==body(f).len()))=>Some(sidecar_event(s,e,m)), _=>None,
        }
    }
}
pub proof fn sidecar_prefix<H>(atomic:bool,start:SidecarTrace<H>,f:Option<Seq<u8>>,events:Seq<(SidecarEvent,Option<H>)>)
    requires sidecar_consistent(start,f),
    ensures sidecar_history(atomic,start,f,events) matches Some(s) ==> {
        let pipe=run(s.ticks,f);
        &&& sidecar_consistent(s,f)
        &&& atomic && run(start.ticks,f).published==0 ==> pipe.published==0 || pipe.published==body(f).len()
        &&& collected(pipe.history)==body(f).take(pipe.seen.len() as int)
        &&& pipe.seen.len()<=sidecar_cursor(s,f).sent+s.copied
        &&& public_rows(pipe.history)==public_events(s.ticks)
    }, decreases events.len(),
{
    if events.len()==0 {stopped_reads(start.ticks,f);} else {
        sidecar_prefix(atomic,start,f,events.drop_last());
        if let Some(s)=sidecar_history(atomic,start,f,events.drop_last()) {
            let (e,m)=events.last();
            if sidecar_permits(s,f,e) {sidecar_observed_step(s,f,e,m);}
        }
    }
}

}
