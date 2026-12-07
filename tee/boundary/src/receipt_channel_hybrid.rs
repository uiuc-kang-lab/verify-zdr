//! Bounded postprocessing of completed public Noise packet traces.
use vstd::prelude::*;
use crate::{
    composition::Transport, effects::Hash, finite_oracle::{self as dist, Law},
    packet_game::Export, receipt_attempts::origin, receipt_demand::{self as demand, Input},
    receipt_experiment::{self as app,Source}, receipt_gate::Leakage,
    transcript::{self,History,Lane,Output,Poll,Schedule},
};

verus! {

pub type Bytes = Seq<u8>;

/// Only fields already released by c_N_init_send and c_client_receipt.
/// The public driver associates a lane with the invocation it scheduled.
pub enum Wire {
    Request(Lane,Bytes),  // raw ciphertext (the game also outputs its frame)
    Receipt(Lane,Bytes),  // public framed digest; no plaintext or raw receive input
}
pub type Trace = Seq<Wire>;
pub struct Packets {pub request:Option<Bytes>, pub receipt:Option<Bytes>}

/// Select the first released field of each kind on the identified lane.
/// This defines a deterministic readout even on empty or repeated entries.
pub open spec fn packets(trace:Trace,lane:Lane)->Packets decreases trace.len() {
    if trace.len()==0 {Packets {request:None,receipt:None}}
    else {
        let p=packets(trace.drop_last(),lane);
        match trace.last() {
            Wire::Request(l,b) if l==lane && p.request is None => Packets {request:Some(b),..p},
            Wire::Receipt(l,b) if l==lane && p.receipt is None => Packets {receipt:Some(b),..p},
            _=>p,
        }
    }
}

pub type Cut<A> = spec_fn(A,History,Lane,Packets)->Leakage;
pub type Network<A> = (A,Trace);
pub struct Sample<T:Transport,A> {pub source:Source<T>,pub network:Network<A>}

pub open spec fn announced<A>(network:Network<A>,cut:Cut<A>,h:History,l:Lane)->Input {
    let p=packets(network.1,l);
    Input {
        leak:cut(network.0,origin(h,l),l,p),
        request:p.request.unwrap_or(Seq::empty()),
        received:Seq::empty(),
    }
}

pub open spec fn fragment(frame:Option<Bytes>,lo:nat,hi:nat)->Bytes {
    let f=frame.unwrap_or(Seq::empty());
    let start=if 4+lo<f.len() {4+lo} else {f.len()};
    let end=if 4+hi<f.len() {4+hi} else {f.len()};
    f.subrange(start as int,end as int)
}

pub open spec fn wire_step<A>(network:Network<A>,cut:Cut<A>,h:History,poll:Poll)->Output {
    let p=packets(network.1,poll.lane);
    let local=announced(network,cut,h,poll.lane);
    let d=demand::demand(local,transcript::consumed(h,poll.lane),poll.limit);
    let suffix=if d.hashes() {fragment(p.receipt,d.lo,d.hi)} else {Seq::empty()};
    Output {poll,bytes:d.request+d.header+suffix}
}

pub open spec fn replay<A>(network:Network<A>,cut:Cut<A>,f:Schedule,h:History,n:nat)->History
    decreases n,
{
    if n==0 {h} else {match f(h) {
        None=>h,Some(p)=>replay(network,cut,f,h.push(wire_step(network,cut,h,p)),(n-1) as nat),
    }}
}

pub proof fn replay_budget<A>(network:Network<A>,cut:Cut<A>,f:Schedule,h:History,n:nat)
    ensures h.len()<=replay(network,cut,f,h,n).len()<=h.len()+n,
    decreases n,
{
    if n>0 {if let Some(p)=f(h) {
        replay_budget(network,cut,f,h.push(wire_step(network,cut,h,p)),(n-1) as nat);
    }}
}

/// The first poll ends at the receipt header. The next poll reads exactly
/// two digest bytes, despite a larger request, because the write cut is 11.
pub proof fn partial_receipt(digest:[u8;32],lane:Lane)
    ensures ({
        let raw=seq![0xa5u8];
        let trace=seq![Wire::Request(lane,raw),Wire::Receipt(lane,crate::offer::word_bytes(32)+digest@)];
        let net=((),trace);
        let cut=|_:(),_:History,_:Lane,_:Packets| Leakage{request:true,receipt:true,written:11};
        let initial=Seq::<Output>::empty();
        let first=wire_step(net,cut,initial,Poll{lane,limit:9});
        let second=wire_step(net,cut,initial.push(first),Poll{lane,limit:99});
        &&& first.bytes==crate::effects::frame(raw)+crate::offer::word_bytes(32)
        &&& second.bytes==digest@.take(2)
    }),
{
    let raw=seq![0xa5u8];
    let frame=crate::offer::word_bytes(32)+digest@;
    let before=seq![Wire::Request(lane,raw)];
    let trace=seq![Wire::Request(lane,raw),Wire::Receipt(lane,frame)];
    let cut=|_:(),_:History,_:Lane,_:Packets| Leakage{request:true,receipt:true,written:11};
    let net=((),trace);let h=Seq::<Output>::empty();
    assert(trace.drop_last() =~= before);
    assert(before.drop_last() =~= Seq::empty());
    reveal_with_fuel(packets,3);
    let f=wire_step(net,cut,h,Poll{lane,limit:9});
    assert(f.bytes =~= crate::effects::frame(raw)+crate::offer::word_bytes(32));
    let next=h.push(f);
    assert(next.drop_last() =~= h);
    let tail=wire_step(net,cut,next,Poll{lane,limit:99});
    assert(tail.bytes =~= digest@.take(2));
}

pub enum Miss {Cut,Request,Receipt}

/// Three local checks use the reached source attempt and primitive wire fields.
/// Receipt comparison occurs only when the current poll intersects digest bytes.
pub open spec fn mismatch<T:Transport,D:Hash,A>(s:Sample<T,A>,cut:Cut<A>,h:History,poll:Poll)->Option<Miss> {
    let x=app::actual(s.source,h,poll.lane).input();
    let packet=packets(s.network.1,poll.lane);
    let d=demand::demand(x,transcript::consumed(h,poll.lane),poll.limit);
    if announced(s.network,cut,h,poll.lane).leak!=x.leak {Some(Miss::Cut)}
    else if x.leak.request && x.leak.written>0 && packet.request!=Some(x.request) {Some(Miss::Request)}
    else if d.hashes() && packet.receipt != Some((Export::Receipt {received:x.received}).observed::<D>()) {Some(Miss::Receipt)}
    else {None}
}

proof fn aligned_step<T:Transport,D:Hash,A>(s:Sample<T,A>,cut:Cut<A>,h:History,poll:Poll,
    digest:spec_fn(Bytes)->[u8;32])
    requires app::actual(s.source,h,poll.lane).valid::<D>(digest), mismatch::<T,D,A>(s,cut,h,poll) is None,
    ensures wire_step(s.network,cut,h,poll)==transcript::next(h,poll,app::actual(s.source,h,poll.lane).writes()),
{
    let attempt=app::actual(s.source,h,poll.lane);
    let x=attempt.input();
    let y=announced(s.network,cut,h,poll.lane);
    let packet=packets(s.network.1,poll.lane);
    let at=transcript::consumed(h,poll.lane);
    let d=demand::demand(x,at,poll.limit);
    let dy=demand::demand(y,at,poll.limit);
    if !x.leak.request || x.leak.written==0 {
        assert(crate::receipt_gate::request_prefix(x.leak,x.request) =~= Seq::<u8>::empty());
        assert(crate::receipt_gate::request_prefix(y.leak,y.request) =~= Seq::<u8>::empty());
    } else {assert(y.request==x.request);}
    assert(d==dy);
    crate::receipt_attempts::source_input::<T,D>(attempt,digest);
    demand::poll_bytes::<D>(x,h,poll);
    let dg=D::digest(x.received)@;
    if d.hashes() {
        let frame=packet.receipt.unwrap();
        assert(frame==crate::offer::word_bytes(32)+dg);
        assert(fragment(packet.receipt,d.lo,d.hi) =~= dg.subrange(d.lo as int,d.hi as int));
    } else {
        assert(d.lo==d.hi);
        assert(dg.subrange(d.lo as int,d.hi as int) =~= Seq::<u8>::empty());
    }
}

pub open spec fn first<T:Transport,D:Hash,A>(s:Sample<T,A>,cut:Cut<A>,f:Schedule,h:History,n:nat)->Option<Miss>
    decreases n,
{
    if n==0 {None} else {match f(h) {
        None=>None,Some(p)=>match mismatch::<T,D,A>(s,cut,h,p) {
            Some(reason)=>Some(reason),
            None=>first::<T,D,A>(s,cut,f,h.push(transcript::next(h,p,app::actual(s.source,h,p.lane).writes())),(n-1) as nat),
        },
    }}
}

pub proof fn same_run<T:Transport,D:Hash,A>(s:Sample<T,A>,cut:Cut<A>,f:Schedule,h:History,n:nat,
    digest:spec_fn(Bytes)->[u8;32])
    requires app::admissible::<T,D>(s.source,f,h,n,digest),first::<T,D,A>(s,cut,f,h,n) is None,
    ensures transcript::run(app::real_stream(s.source),f,h,n)==replay(s.network,cut,f,h,n),
    decreases n,
{
    if n>0 {
        if let Some(poll)=f(h) {
            aligned_step::<T,D,A>(s,cut,h,poll,digest);
            let step=wire_step(s.network,cut,h,poll);
            same_run::<T,D,A>(s,cut,f,h.push(step),(n-1) as nat,digest);
        }
    }
}

pub struct Counts {pub source:nat,pub packet:nat,pub cuts:nat,pub requests:nat,pub receipts:nat}
impl Counts {
    pub open spec fn bad(self)->nat {self.cuts+self.requests+self.receipts}
}

pub open spec fn public_test<A>(cut:Cut<A>,sched:spec_fn(A)->Schedule,o:spec_fn(A,History)->bool,n:nat)
    ->spec_fn(Network<A>)->bool {
    |g:Network<A>| o(g.0,replay(g,cut,sched(g.0),Seq::empty(),n))
}

pub open spec fn public_law<T:Transport,A>(xs:Law<Sample<T,A>>)->Law<Network<A>> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {
        let (s,w)=xs.last();
        public_law(xs.drop_last()).push((s.network,w))
    }
}

pub open spec fn counts<T:Transport,D:Hash,A>(xs:Law<Sample<T,A>>,cut:Cut<A>,sched:spec_fn(A)->Schedule,
    o:spec_fn(A,History)->bool,n:nat)->Counts decreases xs.len() {
    if xs.len()==0 {Counts{source:0,packet:0,cuts:0,requests:0,receipts:0}} else {
        let c=counts::<T,D,A>(xs.drop_last(),cut,sched,o,n);
        let (s,w)=xs.last();
        let f=sched(s.network.0);
        let reason=first::<T,D,A>(s,cut,f,Seq::empty(),n);
        Counts {
            source:c.source+if o(s.network.0,transcript::run(app::real_stream(s.source),f,Seq::empty(),n)) {w} else {0nat},
            packet:c.packet+if public_test(cut,sched,o,n)(s.network) {w} else {0nat},
            cuts:c.cuts+if reason==Some(Miss::Cut) {w} else {0nat},
            requests:c.requests+if reason==Some(Miss::Request) {w} else {0nat},
            receipts:c.receipts+if reason==Some(Miss::Receipt) {w} else {0nat},
        }
    }
}

pub open spec fn ready<T:Transport,D:Hash,A>(xs:Law<Sample<T,A>>,sched:spec_fn(A)->Schedule,n:nat,
    digest:spec_fn(Bytes)->[u8;32])->bool {
    forall|i:int| 0<=i<xs.len() && xs[i].1>0 ==> #[trigger]
        app::admissible::<T,D>(xs[i].0.source,sched(xs[i].0.network.0),Seq::empty(),n,digest)
}

pub open spec fn wins<X>(xs:Law<X>,p:spec_fn(X)->bool)->nat {
    dist::expectation(xs,crate::receipt_public_law::indicator(p))
}

pub proof fn local_bound<T:Transport,D:Hash,A>(xs:Law<Sample<T,A>>,cut:Cut<A>,sched:spec_fn(A)->Schedule,
    o:spec_fn(A,History)->bool,n:nat,digest:spec_fn(Bytes)->[u8;32])
    requires ready::<T,D,A>(xs,sched,n,digest),
    ensures ({
        let x=counts::<T,D,A>(xs,cut,sched,o,n);
        &&& x.source<=x.packet+x.bad() && x.packet<=x.source+x.bad()
        &&& x.bad()<=dist::weight(xs) && x.source<=dist::weight(xs) && x.packet<=dist::weight(xs)
        &&& dist::weight(public_law(xs))==dist::weight(xs)
        &&& x.packet==wins(public_law(xs),public_test(cut,sched,o,n))
    }),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();
        let (s,w)=xs.last();
        assert forall|i:int| 0<=i<prev.len() && prev[i].1>0 implies #[trigger]
            app::admissible::<T,D>(prev[i].0.source,sched(prev[i].0.network.0),Seq::empty(),n,digest)
            by {assert(prev[i]==xs[i]);}
        local_bound::<T,D,A>(prev,cut,sched,o,n,digest);
        assert(public_law(xs).drop_last() =~= public_law(prev));
        let f=sched(s.network.0);
        match first::<T,D,A>(s,cut,f,Seq::empty(),n) {
            None=>if w>0 {assert(xs[xs.len()-1]==(s,w));same_run::<T,D,A>(s,cut,f,Seq::empty(),n,digest);},
            Some(Miss::Cut)|Some(Miss::Request)|Some(Miss::Receipt)=>{},
        }
    }
}

pub open spec fn gap(x:nat,y:nat)->nat {if x>=y {(x-y) as nat} else {(y-x) as nat}}
proof fn scale_le(a:nat,b:nat,w:nat)
    requires a<=b, ensures a*w<=b*w,
{vstd::arithmetic::mul::lemma_mul_inequality(a as int,b as int,w as int);}
proof fn distribute(a:nat,b:nat,w:nat)
    ensures (a+b)*w==a*w+b*w,
{assert((a+b)*w==a*w+b*w) by(nonlinear_arith);}

/// For any two finite populations this is a reduction to the same public
/// packet test on their actual traces and the first local discrepancies.
pub proof fn three_hybrids<T:Transport,D:Hash,A>(left:Law<Sample<T,A>>,right:Law<Sample<T,A>>,
    cut:Cut<A>,sched:spec_fn(A)->Schedule,o:spec_fn(A,History)->bool,n:nat,digest:spec_fn(Bytes)->[u8;32])
    requires ready::<T,D,A>(left,sched,n,digest),ready::<T,D,A>(right,sched,n,digest),
    ensures ({
        let l=counts::<T,D,A>(left,cut,sched,o,n);
        let r=counts::<T,D,A>(right,cut,sched,o,n);
        let wl=dist::weight(left);let wr=dist::weight(right);
        let test=public_test(cut,sched,o,n);
        gap(l.source*wr,r.source*wl)<=gap(wins(public_law(left),test)*wr,wins(public_law(right),test)*wl)
            +l.bad()*wr+r.bad()*wl
    }),
{
    local_bound::<T,D,A>(left,cut,sched,o,n,digest);
    local_bound::<T,D,A>(right,cut,sched,o,n,digest);
    let l=counts::<T,D,A>(left,cut,sched,o,n);
    let r=counts::<T,D,A>(right,cut,sched,o,n);
    let wl=dist::weight(left);let wr=dist::weight(right);
    scale_le(l.source,l.packet+l.bad(),wr);distribute(l.packet,l.bad(),wr);
    scale_le(l.packet,l.source+l.bad(),wr);distribute(l.source,l.bad(),wr);
    scale_le(r.source,r.packet+r.bad(),wl);distribute(r.packet,r.bad(),wl);
    scale_le(r.packet,r.source+r.bad(),wl);distribute(r.source,r.bad(),wl);
}

pub open spec fn variation<X>(xs:Law<X>,ys:Law<X>)->nat {
    let a=crate::receipt_public_law::excess_sum(xs,ys,xs);
    let b=crate::receipt_public_law::excess_sum(ys,xs,ys);
    if a>b {a} else {b}
}

proof fn marginal_test<X>(xs:Law<X>,ys:Law<X>,test:spec_fn(X)->bool)
    requires dist::weight(xs)==dist::weight(ys),
    ensures ({
        let w=dist::weight(xs);let diff=variation(xs,ys);
        &&& wins(xs,test)*w<=wins(ys,test)*w+diff
        &&& wins(ys,test)*w<=wins(xs,test)*w+diff
    }),
{
    crate::receipt_public_law::test_gap(xs,ys,test);
    crate::receipt_public_law::test_gap(ys,xs,test);
}

/// Both guesses refer only to the public test. For a fair challenge bit and
/// common positive arm weight w, guessing success is guess/(2*w).
pub open spec fn guess(pass0:nat,pass1:nat,w:nat)->nat {(w-pass0) as nat+pass1}

pub proof fn wins_bound<X>(xs:Law<X>,test:spec_fn(X)->bool)
    ensures wins(xs,test)<=dist::weight(xs),
    decreases xs.len(),
{if xs.len()>0 {wins_bound(xs.drop_last(),test);}}

/// Separate source-to-channel marginals and the channel's own guessing bound
/// can be supplied independently. The left and right channel laws need not agree.
pub proof fn channel_advantage<T:Transport,D:Hash,A>(left:Law<Sample<T,A>>,right:Law<Sample<T,A>>,
    channel0:Law<Network<A>>,channel1:Law<Network<A>>,cut:Cut<A>,sched:spec_fn(A)->Schedule,
    o:spec_fn(A,History)->bool,n:nat,digest:spec_fn(Bytes)->[u8;32],epsilon:nat)
    requires ready::<T,D,A>(left,sched,n,digest),ready::<T,D,A>(right,sched,n,digest),
        dist::weight(left)==dist::weight(right),dist::weight(channel0)==dist::weight(left),
        dist::weight(channel1)==dist::weight(right),
        ({
            let w=dist::weight(left);let test=public_test(cut,sched,o,n);
            let p=wins(channel0,test);let q=wins(channel1,test);
            guess(p,q,w)<=w+epsilon && guess(q,p,w)<=w+epsilon
        }),
    ensures ({
        let l=counts::<T,D,A>(left,cut,sched,o,n);
        let r=counts::<T,D,A>(right,cut,sched,o,n);
        let w=dist::weight(left);
        gap(l.source*w,r.source*w) <= (epsilon+l.bad()+r.bad())*w
            +variation(public_law(left),channel0)+variation(public_law(right),channel1)
    }),
{
    local_bound::<T,D,A>(left,cut,sched,o,n,digest);
    local_bound::<T,D,A>(right,cut,sched,o,n,digest);
    let l=counts::<T,D,A>(left,cut,sched,o,n);
    let r=counts::<T,D,A>(right,cut,sched,o,n);
    let w=dist::weight(left);let test=public_test(cut,sched,o,n);
    let p=wins(channel0,test);let q=wins(channel1,test);
    wins_bound(channel0,test);wins_bound(channel1,test);
    assert(p<=q+epsilon && q<=p+epsilon);
    scale_le(p,q+epsilon,w);distribute(q,epsilon,w);
    scale_le(q,p+epsilon,w);distribute(p,epsilon,w);
    marginal_test(public_law(left),channel0,test);
    marginal_test(public_law(right),channel1,test);
    three_hybrids::<T,D,A>(left,right,cut,sched,o,n,digest);
    distribute(epsilon,l.bad(),w);distribute(epsilon+l.bad(),r.bad(),w);
}

}
