//! Bounded staging from the protected decoder pipe through a single attempted
//! publication. Recipient-visible effects can precede the userspace return.
use crate::{checked_slot_reads as reads,direct_preparation as prep,mailbox_pipe as fifo,staged_receipt_gate as stage};
use vstd::prelude::*;
verus! {
pub enum Buffer { Collect(Seq<u8>), Ready(Seq<u8>), Failed }

pub open spec fn consume(s:Buffer,r:Option<fifo::Reply>)->Buffer {
    match s {
        Buffer::Collect(b)=>match r {
            Some(fifo::Reply::Bytes(x)) if x.len()>0 && b.len()+x.len()<=1024=>Buffer::Collect(b+x),
            Some(fifo::Reply::Eof)=>Buffer::Ready(b),
            Some(fifo::Reply::Bytes(_)) | Some(fifo::Reply::Again) | Some(fifo::Reply::Error(_))=>Buffer::Failed,
            _=>s,
        },
        _=>s,
    }
}
pub open spec fn buffer<H>(h:fifo::History<H>)->Buffer decreases h.len() {
    if h.len()==0 {Buffer::Collect(Seq::empty())} else {consume(buffer(h.drop_last()),h.last().1)}
}

// These are observations on the sole decoder-to-stage source. An ordinary
// source EOF is distinct from a zero-capacity success. The native stage
// always asks for at least one byte, including when its buffer is full.
pub proof fn frozen_source<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>)
    ensures ({
        let s=reads::run(ticks,record);
        match buffer(s.history) {
            Buffer::Collect(b)=>b==s.seen && b.len()<=1024,
            Buffer::Ready(b)=> s.closed && b==s.seen && b.len()==s.published &&
                b.len()<=1024 && b==reads::body(record).take(s.published as int),
            Buffer::Failed=>true,
        }
    }),
    decreases ticks.len(),
{
    if ticks.len()>0 {
        let p=ticks.drop_last();let s=reads::run(p,record);let e=reads::run(ticks,record);let t=ticks.last();
        frozen_source(p,record);reads::stopped_reads(p,record);reads::stopped_reads(ticks,record);
        if e.history!=s.history {assert(e.history.drop_last() =~= s.history);}
        if let reads::Op::Probe(q,r)=t.op {
            let row=reads::observe(s,t.metadata,q,r,reads::body(record));
            if row.1==Some(fifo::Reply::Eof) {
                assert(s.closed && s.seen.len()==s.published);
            }
        }
    }
}

// The sole stage reader waits for last-writer closure. Its first positive
// demand is always 1025 and its second is always 1. At any stopped producer
// prefix, even a shortened first return cannot publish truncated text.
pub proof fn closed_source_reads<H>(ticks:Seq<reads::Tick<H>>,f:Option<Seq<u8>>,limit:nat)
    requires reads::run(ticks,f).closed, reads::run(ticks,f).seen.len()==0, limit>0,
    ensures ({
        let s=reads::run(ticks,f);
        let body=reads::body(f);
        let data=reads::observe(s,None,fifo::Probe::Read(1025),fifo::Return::Ordinary(limit),body).1;
        let part=reads::bytes(data);
        let after=reads::State{seen:part,..s};
        let probe=reads::observe(after,None,fifo::Probe::Read(1),fifo::Return::Ordinary(1),body).1;
        let accept=part.len()<=1024 && probe==Some(fifo::Reply::Eof);
        &&& accept==(s.published<=1024 && limit>=s.published)
        &&& accept ==> part==body.take(s.published as int)
        &&& (s.published>0 && limit<s.published && limit<=1024) ==> reads::bytes(probe).len()==1
        &&& s.published==0 ==> data==Some(fifo::Reply::Eof) && accept
    })
{
    reads::stopped_reads(ticks,f);
    let s=reads::run(ticks,f);
    let b=reads::body(f);
    let n=if limit<1025 {limit} else {1025nat};
    let k=if n<s.published {n} else {s.published};
    let part=reads::bytes(reads::observe(s,None,fifo::Probe::Read(1025),fifo::Return::Ordinary(limit),b).1);
    assert(part =~= b.take(k as int));
    if k<s.published {
        let after=reads::State{seen:part,..s};
        let probe=reads::observe(after,None,fifo::Probe::Read(1),fifo::Return::Ordinary(1),b).1;
        assert(reads::bytes(probe) =~= b.subrange(k as int,k as int+1));
    }
}

// Reconstruct the accepted source from the two actual kernel demands.
pub open spec fn closed_input<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>,limit:nat)->Option<Seq<u8>> {
    let s=reads::run(ticks,record);
    let b=reads::body(record);
    let first=reads::observe(s,None,fifo::Probe::Read(1025),fifo::Return::Ordinary(limit),b).1;
    let data=reads::bytes(first);
    let after=reads::State{seen:data,..s};
    let eof=reads::observe(after,None,fifo::Probe::Read(1),fifo::Return::Ordinary(1),b).1;
    if data.len()<=1024 && eof==Some(fifo::Reply::Eof) {Some(data)} else {None}
}

// The stage waits for physical EOF, including when the decoder process
// died before it could observe a write return.
pub proof fn closed_sidecar_source<H>(atomic:bool,start:reads::SidecarTrace<H>,f:Option<Seq<u8>>,
    events:Seq<(reads::SidecarEvent,Option<H>)>,s:reads::SidecarTrace<H>,limit:nat)
    requires reads::sidecar_consistent(start,f), reads::sidecar_history(atomic,start,f,events)==Some(s),
        reads::run(s.ticks,f).closed,reads::run(s.ticks,f).seen.len()==0,limit>0,
    ensures ({
        let width=reads::sidecar_cursor(s,f).sent+s.copied;
        let bytes=closed_input(s.ticks,f,limit);
        &&& bytes.is_some()==(width<=1024 && width<=limit)
        &&& bytes.is_some() ==> bytes==Some(reads::body(f).take(width as int))
        &&& atomic && reads::run(start.ticks,f).published==0 && bytes.is_some() ==>
            bytes==Some(Seq::<u8>::empty()) || bytes==Some(reads::body(f))
        &&& bytes.is_some() && s.copied>0 ==> bytes.unwrap().len()>reads::sidecar_cursor(s,f).sent
    })
{
    reads::sidecar_prefix(atomic,start,f,events);
    closed_source_reads(s.ticks,f,limit);
}

// A pending write can already have copied a prefix into the kernel pipe.
// Once the return arrives the stage either finishes or aborts.
pub open spec fn publication<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>,limit:nat,
    w:stage::Writers,c:stage::Times,at:nat,r:Return,k:nat)->(Seq<u8>,stage::Writers) {
    let input=closed_input(ticks,record,limit);
    let b=input.unwrap_or(Seq::empty());
    let allowed=input.is_some() && (b.len()==0 || w.stage.receipt.unwrap().1);
    let bytes=if allowed {b.take(k as int)} else {Seq::empty()};
    let wrote=stage::writer_step(w,stage::WriterCut{at,event:stage::WriterEvent::Write(allowed && k>0)},c,bytes);
    let success=allowed && successful(r,k,b.len());
    (bytes,if r is Pending {wrote} else {stage::writer_step(wrote,stage::WriterCut{at,event:if success {
        stage::WriterEvent::FinishStage} else {stage::WriterEvent::AbortStage}},c,bytes)})
}

pub proof fn closed_publication<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>,limit:nat,
    w:stage::Writers,c:stage::Times,at:nat,r:Return,k:nat)
    requires reads::run(ticks,record).closed,reads::run(ticks,record).seen.len()==0,limit>0,
        w.stage.buffered && !w.stage.closed && w.stage.write_time.is_none() && w.stage.now<=at,
        stage::gate(w.stage,c,at),
        closed_input(ticks,record,limit) matches Some(b) ==> consistent(r,k,b.len()),
    ensures ({
        let s=reads::run(ticks,record);
        let input=closed_input(ticks,record,limit);
        let b=input.unwrap_or(Seq::empty());
        let allowed=input.is_some() && (s.published==0 || w.stage.receipt.unwrap().1);
        let (bytes,end)=publication(ticks,record,limit,w,c,at,r,k);
        let success=allowed && successful(r,k,b.len());
        &&& bytes.len()==(if allowed {k} else {0nat})
        &&& allowed==(s.published<=1024 && s.published<=limit && (s.published==0 || w.stage.receipt.unwrap().1))
        &&& bytes.is_prefix_of(reads::body(record))
        &&& allowed ==> bytes==reads::body(record).take(k as int)
        &&& end.stage.write_time.is_some()==(allowed && k>0)
        &&& end.stage.write_time.is_some() ==> record.is_some() && crate::isolated_qwen::render(record).is_some()
            && crate::joined_slot_handoff::run(s.cuts,record).input==record
        &&& success ==> bytes==reads::body(record).take(s.published as int)
        &&& end.stage.closed==!(r is Pending)
        &&& end.stage_aborted==(w.stage_aborted || (!(r is Pending) && !success))
        &&& stage::last_closed(end)==(!(r is Pending) && (w.guard_retired || w.guard_dropped))
        &&& !w.stage.receipt.unwrap().1 ==> bytes.len()==0 && end.stage.write_time.is_none()
    })
{
    closed_source_reads(ticks,record,limit);
    reads::stopped_reads(ticks,record);
    if let Some(b)=closed_input(ticks,record,limit) {
        let s=reads::run(ticks,record);
        assert(b==reads::body(record).take(s.published as int));
        assert(b.take(k as int) =~= reads::body(record).take(k as int));
    }
}

// A killed helper can leave an unacknowledged copy in the closed FIFO.
pub proof fn abandoned_sidecar_release<H>(atomic:bool,start:reads::SidecarTrace<H>,f:Option<Seq<u8>>,
    events:Seq<(reads::SidecarEvent,Option<H>)>,s:reads::SidecarTrace<H>,limit:nat,
    w:stage::Writers,c:stage::Times,at:nat)
    requires reads::sidecar_consistent(start,f), reads::sidecar_history(atomic,start,f,events)==Some(s),
        s.abandoned,s.copied>0,reads::run(s.ticks,f).closed,reads::run(s.ticks,f).seen.len()==0,
        reads::run(start.ticks,f).published==0,reads::body(f).len()<=1024,limit>=reads::body(f).len(),
        w.stage.buffered && !w.stage.closed && w.stage.write_time.is_none() && w.stage.now<=at,
        stage::gate(w.stage,c,at),
    ensures ({
        let width=reads::sidecar_cursor(s,f).sent+s.copied;
        let src=closed_input(s.ticks,f,limit).unwrap();
        let bit=w.stage.receipt.unwrap().1;
        let cut=stage::WriterCut{at,event:stage::WriterEvent::Write(bit)};
        let emitted=if bit {src} else {Seq::empty()};
        let end=stage::writer_step(w,cut,c,emitted);
        &&& end.stage.write_time.is_some()==bit
        &&& bit ==> emitted==reads::body(f).take(width as int) && emitted.len()>reads::sidecar_cursor(s,f).sent
        &&& atomic && bit ==> emitted==reads::body(f)
        &&& !bit ==> emitted.len()==0
    })
{
    reads::sidecar_prefix(atomic,start,f,events);
    closed_sidecar_source(atomic,start,f,events,s,limit);
    let width=reads::sidecar_cursor(s,f).sent+s.copied;
    closed_publication(s.ticks,f,limit,w,c,at,Return::Returned(width),width);
}

// accepted is the number of source bytes made visible at the kernel cut.
// Returned is the nonnegative syscall byte count; Error is a terminal error;
// Pending also covers a stop before a completed system call is observed.
// Permit a prefix to survive an unsuccessful call on an unbound platform.
pub enum Return { Pending, Error, Returned(nat) }
pub open spec fn consistent(r:Return,k:nat,n:nat)->bool {
    k<=n && (r matches Return::Returned(count) ==> count==k)
}
pub open spec fn successful(r:Return,k:nat,n:nat)->bool {r==Return::Returned(n) && k==n}

pub proof fn accepted_source<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>,source:Seq<u8>,
    s:stage::Writers,c:stage::Times,at:nat,k:nat,r:Return)
    requires buffer(reads::run(ticks,record).history)==Buffer::Ready(source),
        source.len()>0,consistent(r,k,source.len()),s.stage.buffered && !s.stage.closed &&
        s.stage.write_time.is_none() && s.stage.now<=at && s.stage.installed &&
        c.target<=at && stage::visible(s.stage.receipt,c.delay,at),
    ensures ({
        let b=source.take(k as int);
        let w=stage::writer_step(s,stage::WriterCut{at,event:stage::WriterEvent::Write(k>0)},c,b);
        let finish=if successful(r,k,source.len()) {stage::WriterEvent::FinishStage} else {stage::WriterEvent::AbortStage};
        let end=stage::writer_step(w,stage::WriterCut{at,event:finish},c,b);
        &&& b==reads::body(record).take(k as int)
        &&& w.stage.write_time.is_some()==(k>0) && !w.stage.closed
        &&& successful(r,k,source.len()) ==> b==source
        &&& !(r is Pending) ==> end.stage.closed && end.stage_aborted==(s.stage_aborted || !successful(r,k,source.len()))
        &&& r matches Return::Returned(count) ==> (count<source.len() ==> !successful(r,k,source.len()) && b.len()==count)
    }),
{
    let pipe=reads::run(ticks,record);
    frozen_source(ticks,record);
    reads::stopped_reads(ticks,record);
    assert(source==reads::body(record).take(pipe.published as int));
    assert(k<=source.len()==pipe.published<=reads::body(record).len());
    assert(source.take(k as int) =~= reads::body(record).take(k as int));
    if k==source.len() {assert(source.take(k as int) =~= source);}
}
// Bind the body used by the post-gate reader to a particular one-shot
// producer registration. Empty output can also follow a missed ticket.
pub proof fn ticketed_prefix<H>(before:Seq<prep::Cut>,record:Seq<u8>,
    ticks:Seq<reads::Tick<H>>,source:Seq<u8>,k:nat)
    requires record.len()==16,k<=source.len(),
        buffer(reads::run(ticks,prep::run(before,record).frozen).history)==Buffer::Ready(source),
    ensures ({
        let saved=prep::run(before,record);
        let s=reads::run(ticks,saved.frozen);
        &&& source.take(k as int)==reads::body(Some(record)).take(k as int)
        &&& k>0 ==> saved.bit==Some(true) && saved.registered.is_some() &&
            saved.registered.unwrap().0<0 && saved.registered.unwrap().1==record
        &&& source==reads::body(saved.frozen).take(s.published as int)
    }),
{
    let saved=prep::run(before,record);
    prep::provenance(before,record);
    frozen_source(ticks,saved.frozen);
    reads::stopped_reads(ticks,saved.frozen);
    if saved.frozen.is_none() {
        assert(reads::body(saved.frozen).len()==0);
        assert(source.take(k as int) =~= reads::body(Some(record)).take(k as int));
    } else {
        assert(source.take(k as int) =~= reads::body(Some(record)).take(k as int));
    }
}

}

verus! {
// Only the receipt check must beat the capture deadline. The staged write
// may reach the kernel later, even after that deadline has passed.
pub proof fn timed_closed_publication<H>(ticks:Seq<reads::Tick<H>>,record:Option<Seq<u8>>,limit:nat,
    ops:Seq<stage::TimerAction>,after_snapshot:Seq<stage::TimerAction>,wake:nat,deadline:nat,w:stage::Writers,c:stage::Times,checked:nat,at:nat,r:Return,k:nat,combined:bool)
    requires reads::run(ticks,record).closed,reads::run(ticks,record).seen.len()==0,limit>0,
        w.stage.buffered && !w.stage.closed && w.stage.write_time.is_none() && w.stage.now<=at,
        (!combined ==> c.target<=checked),wake<=checked,checked<deadline,checked<=at,!(r is Pending),
        ({
            let timer=stage::receipt_timer(ops,deadline,c.delay,if combined {c.target} else {0nat});
            &&& timer.registration is Attached && timer.target<=wake
            &&& w.stage.receipt==timer.receipt && w.stage.installed==timer.receipt.is_some()
        }),
        closed_input(ticks,record,limit) matches Some(b) ==> consistent(r,k,b.len()),
    ensures ({
        let s=reads::run(ticks,record);
        let timer=stage::receipt_timer(ops,deadline,c.delay,if combined {c.target} else {0nat});
        let input=closed_input(ticks,record,limit);
        let allowed=input.is_some() && (s.published==0 || timer.receipt.unwrap().1);
        let bytes=if allowed {input.unwrap().take(k as int)} else {Seq::empty()};
        let write=stage::writer_step(w,stage::WriterCut{at,event:stage::WriterEvent::Write(allowed && k>0)},c,bytes);
        &&& combined ==> c.target<=wake && timer.receipt.unwrap().0+c.delay<=wake &&
            stage::receipt_timer(ops+after_snapshot,deadline,c.delay,c.target).receipt==timer.receipt
        &&& c.target<=checked
        &&& timer.rearms==1 && timer.receipt.is_some()
        &&& timer.receipt.unwrap().0+c.delay<=checked
        &&& allowed==(s.published<=1024 && s.published<=limit && (s.published==0 || timer.receipt.unwrap().1))
        &&& bytes.is_prefix_of(reads::body(record))
        &&& allowed ==> bytes==reads::body(record).take(k as int)
        &&& write.stage.write_time.is_some()==(allowed && k>0)
        &&& write.stage.write_time.is_some() ==> record.is_some() && crate::isolated_qwen::render(record).is_some()
            && crate::joined_slot_handoff::run(s.cuts,record).input==record
        &&& !timer.receipt.unwrap().1 ==> bytes.len()==0 && write.stage.write_time.is_none()
    })
{
    stage::receipt_timer_gate(ops,deadline,c,w.stage,checked,if combined {c.target} else {0nat});
    if combined {stage::sampled_receipt_gate(ops,after_snapshot,deadline,c,w.stage,wake,checked);}
    closed_source_reads(ticks,record,limit);
    closed_publication(ticks,record,limit,w,c,at,r,k);
}
}
