//! Recipient probes at native frame and stage write cuts, including in-flight copies.
//! The kernel can expose any accepted prefix. Authentic records fix its byte values.
use crate::{checked_slot_reads as reads, isolated_qwen as qwen, mailbox_pipe as fifo,
    postcut_decode as decode, staged_receipt_gate as gate, staged_source as source,
    withheld_guard_joint as joint};
pub use crate::staged_source::publication;
use confined_boundary::records::RESPONSE_HEADER;
use confined_inference::v3_wire as wire;
use vstd::prelude::*;

verus! {

pub open spec fn widths(q:fifo::Probe,r:fifo::Return,n:nat,m:nat,same_closed:bool)->bool {
    match r {
        fifo::Return::Ordinary(bound)=>match fifo::effective(q,bound) {
            fifo::Probe::Count=>n==m,
            fifo::Probe::Poll=>(n>0)==(m>0) && same_closed,
            fifo::Probe::Read(k) if k>0 && (n==0 || m==0)=>n==m && same_closed,
            fifo::Probe::Read(k)=>(if n<k {n} else {k})==(if m<k {m} else {k}),
        },
        _=>true,
    }
}

pub proof fn published_probe<H,O>(ticks:Seq<reads::Tick<H>>,guest:Option<Seq<u8>>,cover:Option<Seq<u8>>,
    limit:nat,w:gate::Writers,c:gate::Times,at:nat,r:source::Return,k:nat,context:joint::Kernel<O>,
    entry:joint::Entry<O>,q:fifo::Probe,weights:Seq<f32>,user:Seq<u8>,gr:Seq<u8>,cr:Seq<u8>,
    g_stop:bool,c_stop:bool)
    requires reads::run(ticks,guest).closed,reads::run(ticks,guest).seen.len()==0,limit>0,
        w.stage.buffered && !w.stage.closed && w.stage.write_time.is_none() && w.stage.now<=at,
        gate::gate(w.stage,c,at),
        source::closed_input(ticks,guest,limit) matches Some(b) ==> source::consistent(r,k,b.len()),
        guest matches Some(b) ==> qwen::request_for(user,gr) && wire::genuine(weights,gr,b,g_stop),
        cover matches Some(b) ==> qwen::request_for(user,cr) && wire::genuine(weights,cr,b,c_stop),
        context.cursor<=publication(ticks,guest,limit,w,c,at,r,k).0.len(),
        context.cursor<=reads::body(cover).len(), context.result==entry.1,
    ensures ({
        let p=publication(ticks,guest,limit,w,c,at,r,k);
        let d=joint::Kernel{body:p.0,state:p.1,..context};
        let pending=reads::body(cover).skip(d.cursor as int);
        let closed=joint::live(d)==Set::<nat>::empty();
        let matched=widths(q,d.result,(d.body.len()-d.cursor) as nat,pending.len(),closed==entry.2);
        let pipe=fifo::Snapshot{closed,..gate::sampled_pipe(d.state)};
        &&& d.state.stage.closed==!(r is Pending)
        &&& d.body.len()==(if source::closed_input(ticks,guest,limit).is_some() && w.stage.receipt.unwrap().1 {k} else {0nat})
        &&& d.state.stage.write_time.is_some()==(d.body.len()>0)
        &&& d.body.len()>0 ==> joint::payload_sample(d,pending,entry,q)==matched
        &&& d.body.len()>0 && matched ==> fifo::row(fifo::Step{metadata:(),result:d.result,pipe},
            d.cursor,d.body,q).1==joint::response(entry,pending,Some(q))
    })
{
    source::closed_publication(ticks,guest,limit,w,c,at,r,k);
    let p=publication(ticks,guest,limit,w,c,at,r,k);
    let d=joint::Kernel{body:p.0,state:p.1,..context};
    let pending=reads::body(cover).skip(d.cursor as int);
    let n=(d.body.len()-d.cursor) as nat;
    let m=pending.len();
    if let fifo::Return::Ordinary(bound)=d.result {
        if let fifo::Probe::Read(room)=fifo::effective(q,bound) {
            let actual=if n<room {n} else {room};
            let ideal=if m<room {m} else {room};
            let slice=d.body.subrange(d.cursor as int,(d.cursor+actual) as int);
            let want=pending.take(ideal as int);
            assert(slice.len()==actual && want.len()==ideal);
            if actual==ideal {
                let end=d.cursor+actual;
                decode::released_prefixes(weights,user,gr,cr,guest,cover,g_stop,c_stop,end,end);
                assert(slice =~= reads::body(guest).take(end as int).skip(d.cursor as int));
                assert(want =~= reads::body(cover).take(end as int).skip(d.cursor as int));
            }
        }
    }
    if d.body.len()>0 && joint::payload_sample(d,pending,entry,q) {
        joint::admitted_probe(d,pending,entry,q);
    }
}

// A single protected delivery initializes the ideal byte queue. Subsequent
// rounds advance its native cursor only by bytes actually returned.
pub proof fn queued_cursor<O>(record:Option<Seq<u8>>,cursor:nat,e:joint::Entry<O>,
    q:Option<fifo::Probe>,reply:Option<fifo::Reply>)
    requires cursor<=reads::body(record).len(),
        reply==joint::response(e,reads::body(record).skip(cursor as int),q),
    ensures ({
        let original=joint::available(record,seq![],|bytes| crate::sealed_reader::text(bytes));
        let pending=original.skip(cursor as int);
        let advanced=cursor+fifo::consumed(reply);
        &&& original==reads::body(record)
        &&& advanced<=original.len()
        &&& pending.skip(fifo::consumed(reply) as int)==original.skip(advanced as int)
        &&& q.is_none() ==> advanced==cursor
    })
{
    let original=reads::body(record);
    let pending=original.skip(cursor as int);
    assert(joint::available(record,seq![],|bytes| crate::sealed_reader::text(bytes)) =~= original);
    assert(fifo::consumed(reply)<=pending.len());
    assert(pending.skip(fifo::consumed(reply) as int) =~= original.skip((cursor+fifo::consumed(reply)) as int));
}

// Use the actual prefix already copied by the kernel, including an unreturned
// copy from the current write. The stage has its own independent write cut.
pub open spec fn frame_at_stop(frame:Seq<u8>,returns:Seq<int>,inflight:nat)->Seq<u8> {
    let w=decode::frame_writer(frame,returns);
    let pos=w.emitted.len() as int;
    w.emitted+frame.subrange(pos,pos+inflight)
}

pub struct StageProbe {
    pub before:gate::Writers,pub times:gate::Times,pub at:nat,pub limit:nat,
    pub outcome:source::Return,pub accepted:nat,pub cursor:nat,pub closed:bool,
    pub query:fifo::Probe,pub result:fifo::Return,
}

pub open spec fn stage_ready<H>(s:StageProbe,ticks:Seq<reads::Tick<H>>,selected:Option<Seq<u8>>)->bool {
    let w=s.before;
    &&& reads::run(ticks,selected).closed && reads::run(ticks,selected).seen.len()==0 && s.limit>0
    &&& w.stage.buffered && !w.stage.closed && w.stage.write_time.is_none() && w.stage.now<=s.at
    &&& gate::gate(w.stage,s.times,s.at)
    &&& source::closed_input(ticks,selected,s.limit) matches Some(b) ==> source::consistent(s.outcome,s.accepted,b.len())
}

pub fn framed_publication<H>(storage:&[u8],used:usize,status:u8,ready:bool,
    Ghost(returns):Ghost<Seq<int>>,Ghost(inflight):Ghost<nat>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,Ghost(s):Ghost<StageProbe>)->(frame:[u8;17])
    requires RESPONSE_HEADER<=used<=storage.len(),
    ensures ({
        let writer=decode::frame_writer(frame@,returns);
        let width=writer.emitted.len()+inflight;
        let selected=decode::gated_frame(frame_at_stop(frame@,returns,inflight));
        let text=decode::authorized(storage@,used,status,ready);
        let answer=text.unwrap_or(Seq::empty());
        let reader=reads::run(ticks,selected);
        decode::bounded_frame_returns(frame@,returns) && width<=17 && (writer.open || inflight==0) ==> {
            &&& selected.is_some()==(width==17)
            &&& reads::body(selected)==(if width==17 {answer} else {seq![]})
            &&& reads::collected(reader.history).is_prefix_of(answer)
            &&& width<17 || text.is_none() ==> reader.published==0
            &&& stage_ready(s,ticks,selected) ==> {
                let p=publication(ticks,selected,s.limit,s.before,s.times,s.at,s.outcome,s.accepted);
                let pipe=fifo::Snapshot{closed:s.closed,..gate::sampled_pipe(p.1)};
                let row=fifo::row(fifo::Step{metadata:(),result:s.result,pipe},s.cursor,p.0,s.query);
                &&& p.0.is_prefix_of(answer)
                &&& p.1.stage.write_time.is_some()==(p.0.len()>0)
                &&& p.1.stage.closed==!(s.outcome is Pending)
                &&& p.0.len()>0 ==> width==17 && text.is_some() && p.0.len()==s.accepted
                    && s.before.stage.receipt.unwrap().1
                &&& width<17 || text.is_none() ==> p.0.len()==0 && p.1.stage.write_time.is_none()
                &&& s.cursor<=p.0.len() ==> {
                    let bytes=reads::bytes(row.1);
                    &&& s.cursor+bytes.len()<=p.0.len()
                    &&& bytes==answer.subrange(s.cursor as int,(s.cursor+bytes.len()) as int)
                }
            }
        }
    })
{
    let frame=decode::direct_frame_stop(storage,used,status,ready,Ghost(returns),Ghost(inflight));
    proof {
        let writer=decode::frame_writer(frame@,returns);
        let width=writer.emitted.len()+inflight;
        let selected=decode::gated_frame(frame_at_stop(frame@,returns,inflight));
        let answer=decode::authorized(storage@,used,status,ready).unwrap_or(Seq::empty());
        if decode::bounded_frame_returns(frame@,returns) && width<=17 && (writer.open || inflight==0) {
            reads::stopped_reads(ticks,selected);
            let reader=reads::run(ticks,selected);
            assert(reader.seen =~= answer.take(reader.seen.len() as int));
            if stage_ready(s,ticks,selected) {
                source::closed_publication(ticks,selected,s.limit,s.before,s.times,s.at,s.outcome,s.accepted);
                let p=publication(ticks,selected,s.limit,s.before,s.times,s.at,s.outcome,s.accepted);
                assert(p.0 =~= answer.take(p.0.len() as int));
                if s.cursor<=p.0.len() {
                    let pipe=fifo::Snapshot{closed:s.closed,..gate::sampled_pipe(p.1)};
                    let row=fifo::row(fifo::Step{metadata:(),result:s.result,pipe},s.cursor,p.0,s.query);
                    let bytes=reads::bytes(row.1);
                    if let fifo::Return::Ordinary(bound)=s.result {
                        if let fifo::Probe::Read(cap)=fifo::effective(s.query,bound) {
                            let end=if s.cursor+cap<p.0.len() {s.cursor+cap} else {p.0.len()};
                            if p.0.len()>0 && (cap==0 || s.cursor<p.0.len()) {
                                assert(bytes =~= p.0.subrange(s.cursor as int,end as int));
                            }
                        }
                    }
                    assert(bytes =~= answer.subrange(s.cursor as int,(s.cursor+bytes.len()) as int));
                }
            }
        }
    }
    frame
}

}
