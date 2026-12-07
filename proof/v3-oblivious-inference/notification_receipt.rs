//! Service-bound origin's private notification result, with a physically identified packet copy.
use crate::{atomic_receiver_game as receiver,receipt_time_profile as timing,
    retired_epoch::{self as epoch,checkpoint::birth,Registry,Task}};
use vstd::prelude::*;
#[path="notification_receipt_table.rs"]
pub mod table;
verus! {

pub struct Packet {pub data:Seq<u8>,pub pid:nat,pub uid:nat}
pub struct Return {
    pub n:int,pub trunc:bool,pub ctrunc:bool,
    // Normalized kernel cmsghdr list: (cmsg_len, level, type).
    pub headers:Seq<(nat,int,int)>,pub packet:Packet,
}
pub open spec fn decode(r:Return,pid:nat,uid:nat)->Option<u8> {
    if r.n==1 && !r.trunc && !r.ctrunc && r.headers==seq![(28nat,1int,2int)]
        && r.packet.data.len()==1 && r.packet.data[0]<=1
        && r.packet.pid==pid && r.packet.uid==uid {Some(r.packet.data[0])} else {None}
}
// PC projection of the enrolled main image. Called helpers (including the
// receive wrapper) remain in raw even when they execute on the origin thread.
pub open spec fn caller_pc(pc:u64)->bool {
    0x1a2fc0<=pc<0x1a3274 || 0x1a4511<=pc<0x1a457b
}
pub struct Cut {
    pub current:nat,pub issue_send:nat,pub issue_recv:nat,
    pub recv_return:Option<nat>,pub now_return:Option<nat>,
}
pub open spec fn origin_value(n:nat,r:Return,pid:nat,uid:nat)->Option<u8> {
    if n>=118 {decode(r,pid,uid)} else {None}
}
pub open spec fn sampled(n:nat,r:Return,pid:nat,uid:nat,selector:bool,
    stamp:nat,target:nat)->timing::Candidate {
    if n==135 && origin_value(n,r,pid,uid)==Some(receiver::wire(!selector)) && stamp>=target {
        Some((!selector,stamp))
    } else {None}
}
// Common-cut sender progress, queued packet identity and an ordinary successful
// receive. Packet bytes/credentials are keyed by lifetime, never by a reused VA.
// Sender may be suspended at the syscall while the origin receives the packet.
pub proof fn joined(reg:Registry,earlier:birth::Trace,x:birth::Trace,sender:Task,origin:Task,k:super::Kernel,
    pcs:Seq<u64>,w:timing::PacketCopy,packets:spec_fn(nat)->Packet,
    bit:bool,expected_pid:nat,euid:nat,r:Return,c:Cut,selector:bool,stamp:nat,target:nat,seen:timing::Stamp)
    requires sender!=origin,reg(origin) is Adapter,
        birth::checked(reg,earlier,sender,origin),birth::checked(reg,x,sender,origin),
        pcs==birth::selected(reg,earlier,origin)+birth::selected(reg,x,origin),
        super::readout(reg,x,sender,true,k),birth::selected(reg,x,sender).len()>=113,
        timing::covered_copy(w), c.issue_send<=w.send_at && c.issue_recv<=w.copy_at<=c.current,
        (packets)(w.sent)==(Packet{data:seq![receiver::wire(bit)],pid:expected_pid,uid:euid}),
        r.packet==(packets)(w.selected),expected_pid>0,
        r.n==1 && !r.trunc && !r.ctrunc && r.headers==seq![(28nat,1int,2int)],
        birth::prefix(pcs.filter(|pc:u64|caller_pc(pc)),table::pcs()),
        pcs.filter(|pc:u64|caller_pc(pc)).len()>=68,
        c.recv_return matches Some(t) ==> w.copy_at<=t<=c.current,
        pcs.filter(|pc:u64|caller_pc(pc)).len()>68 ==> c.recv_return is Some,
        c.now_return matches Some(t) ==> c.recv_return is Some && c.recv_return.unwrap()<=t<=c.current,
        pcs.filter(|pc:u64|caller_pc(pc)).len()>122 ==> c.now_return is Some,
    ensures ({
        let visible=pcs.filter(|pc:u64|caller_pc(pc));let n=visible.len();let s=birth::selected(reg,x,sender).len();
        &&& w.selected==w.sent && decode(r,expected_pid,euid)==Some(receiver::wire(bit))
        &&& n<=135 && n<=pcs.len() && s<=204
        &&& epoch::amount(reg,earlier.runs+x.runs,None)>=n+s
        &&& epoch::amount(reg,earlier.runs+x.runs,None)==pcs.len()+s
            +birth::selected(reg,earlier,sender).len()
            +birth::others(reg,earlier.runs,sender,origin)+birth::others(reg,x.runs,sender,origin)
        &&& n==68 ==> visible.last()==0x1a312b
        &&& n==69 ==> visible.last()==0x1a3131
        &&& n==118 ==> visible.last()==0x1a304a
        &&& n==122 ==> visible.last()==0x1a4548
        &&& n==135 ==> visible.last()==0x1a4579
        &&& c.recv_return is None ==> n==68
        &&& c.now_return is None ==> n<=122
        &&& n>=118 ==> origin_value(n,r,expected_pid,euid)==Some(receiver::wire(bit))
        &&& k.send is None ==> s==113
        &&& sampled(n,r,expected_pid,euid,selector,stamp,target)==
            if n==135 && bit!=selector && stamp>=target {Some((bit,stamp))} else {None}
        &&& timing::at_receipt(seen,Some(bit),sampled(n,r,expected_pid,euid,selector,stamp,target))==
            if seen is None && n==135 && bit!=selector && stamp>=target {Some(stamp)} else {None}
    }),
{
    birth::partition(reg,earlier,sender,origin);
    birth::partition(reg,x,sender,origin);
    epoch::joined(reg,earlier.runs,x.runs,None);
    timing::copied_dispatch_origin(w);
    super::tail_amount(reg,x,sender,true,k);
    table::length();table::landmarks();
    let visible=pcs.filter(|pc:u64|caller_pc(pc));
    assert(visible.last()==visible[visible.len()-1]);
    pcs.lemma_filter_len(|pc:u64|caller_pc(pc));
    assert(seq![receiver::wire(bit)][0]==receiver::wire(bit));
    if bit {} else {}
}
}
