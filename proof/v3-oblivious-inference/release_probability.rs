//! Public calibration of a single early-admission decision.
use crate::{addressed::{self,Address},calibration as c,distance as d,experiment,
    history_distance as laws,joint as j,retained_pipe as pipe,write_skew as skew};
use vstd::prelude::*;

verus! {

// An ordinary ticket decides only whether the recipient may write. The
// protected transition still enforces custody, authorization and capacity.
pub open spec fn ticket_tick(ticket:nat,early:nat,done:bool)->pipe::Tick {
    pipe::Tick{writer_done:done,grant:ticket<early,close_writer:false}
}

pub open spec fn count(k:nat,early:nat,test:spec_fn(bool)->bool)->nat
    decreases k,
{
    if k==0 {0} else {
        count((k-1) as nat,early,test)+(if test(k-1<early) {1nat} else {0nat})
    }
}

pub proof fn uniform(k:nat,early:nat,test:spec_fn(bool)->bool)
    ensures ({
        let hits=if early<k {early} else {k};
        count(k,early,test) as int==laws::votes(test(true),test(false),hits,k)
    }),
    decreases k,
{
    if k>0 {uniform((k-1) as nat,early,test);}
}

pub proof fn release_ticket(owner:Address,q:experiment::State<()>,buf:Seq<u8>,cap:nat,
    handed:bool,done:bool,ticket:nat,early:nat)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),
        buf.len()<=cap,
    ensures ({
        let record=q.0.awaiting_receipt[addressed::key(owner)].record;
        let next=pipe::advance(owner,pipe::waiting(owner,q,buf,handed),ticket_tick(ticket,early,done),cap);
        if ticket<early && (handed || done) && buf.len()+record.len()<=cap {
            next==(addressed::poll(q,owner,true).0,skew::view(buf+record))
        } else {next==pipe::waiting(owner,q,buf,handed || done)}
    }),
{
    pipe::backpressure(owner,q,buf,cap,handed,done,ticket<early,None);
}

// low, high and the unknown true mass use denominator n. Doubling the
// simulator's denominator represents half-integer midpoints exactly.
pub proof fn midpoint_test(low:nat,mass:nat,high:nat,n:nat,pick:spec_fn(bool)->bool)
    requires n>0, low<=mass<=high<=n,
    ensures ({
        let diff=2*(count(n,mass,pick) as int)-count(2*n,low+high,pick) as int;
        let budget=if pick(true)==pick(false) {0} else {high as int-low as int};
        &&& -budget<=diff<=budget
        &&& pick(true)!=pick(false) && (mass==low || mass==high) ==> (diff==budget || diff== -budget)
    }),
{
    uniform(n,mass,pick);
    uniform(2*n,low+high,pick);
}

pub open spec fn interval<S,A,C,P>(owner:Address,cap:nat,net:skew::Public<S,A,C,P>,
    env:j::Env<P,pipe::Request>,host:j::Host<P,A>,state:S,q:experiment::State<()>,buf:Seq<u8>,
    tape:Seq<C>,handed:bool,done:bool,ticket:nat,early:nat)->j::History<P> {
    let next=pipe::advance(owner,pipe::waiting(owner,q,buf,handed),ticket_tick(ticket,early,done),cap);
    j::run(pipe::world(owner,cap,skew::paused(net)),env,host,(state,next),Seq::empty(),tape)
}

pub proof fn midpoint<S,A,C,P>(owner:Address,cap:nat,net:skew::Public<S,A,C,P>,
    env:j::Env<P,pipe::Request>,host:j::Host<P,A>,state:S,q:experiment::State<()>,buf:Seq<u8>,
    tape:Seq<C>,handed:bool,done:bool,ticket:nat,low:nat,mass:nat,high:nat,n:nat,test:d::Test<j::History<P>>)
    requires n>0, low<=mass<=high<=n,
        q.0.awaiting_receipt.contains_key(addressed::key(owner)),
        buf.len()<=cap,
    ensures ({
        let view=|k:nat,t:nat| interval(owner,cap,net,env,host,state,q,buf,tape,handed,done,k,t);
        let on=view(0,1);let off=view(1,1);
        let pick=|early:bool| test(if early {on} else {off});
        let diff=2*(count(n,mass,pick) as int)-count(2*n,low+high,pick) as int;
        let late=(state,pipe::waiting(owner,q,buf,handed || done));
        let length=q.0.awaiting_receipt[addressed::key(owner)].record.len();
        let detectable=(handed || done) && buf.len()+length<=cap && length>0 &&
            skew::public_demand(owner,cap,net,env,host,late,Seq::empty(),tape)>buf.len();
        let budget=if detectable {high as int-low as int} else {0};
        &&& view(ticket,mass)==if ticket<mass {on} else {off}
        &&& view(ticket,low+high)==if ticket<low+high {on} else {off}
        &&& detectable==(on!=off)
        &&& -budget<=diff<=budget
        &&& test(on)!=test(off) && (mass==low || mass==high) ==> (diff==budget || diff== -budget)
    }),
{
    hide(pipe::advance);
    hide(j::run);
    hide(skew::public_demand);
    release_ticket(owner,q,buf,cap,handed,done,0,1);
    release_ticket(owner,q,buf,cap,handed,done,1,1);
    skew::joint_interval(owner,cap,net,env,host,state,q,buf,Seq::empty(),tape,handed || done);
    let on=interval(owner,cap,net,env,host,state,q,buf,tape,handed,done,0,1);
    let off=interval(owner,cap,net,env,host,state,q,buf,tape,handed,done,1,1);
    midpoint_test(low,mass,high,n,|early:bool| test(if early {on} else {off}));
}

pub proof fn calibrated<V>(early:laws::Bins<V>,late:laws::Bins<V>,low:real,p:real,high:real,
    f:real,s:real,alternative:real,test:d::Test<V>)
    requires laws::qualified(early),laws::qualified(late),0real<=low<=p<=high<=1real,c::probability(alternative),
        d::variation(early)<=f, d::variation(late)<=s, c::probability(f), c::probability(s),
    ensures ({
        let q=c::weight(low,high,f,s);
        let risk=c::endpoint_cost(low,high,q,f,s);
        let actual=p*laws::rate(early,test,true)+(1real-p)*laws::rate(late,test,true);
        let simulated=q*laws::rate(early,test,false)+(1real-q)*laws::rate(late,test,false);
        &&& low<=q<=high
        &&& -risk<=actual-simulated<=risk
        &&& risk<=c::endpoint_cost(low,high,alternative,f,s)
    }),
{
    d::normalized_total_variation(early);
    d::normalized_total_variation(late);
    let q=c::weight(low,high,f,s);
    c::minimax(low,high,p,alternative,f,s);
    laws::mixture_bound(early,late,p,q,test);
    let x=c::lower(p,q);let y=c::lower(1real-p,1real-q);
    assert(x*d::variation(early)<=x*f) by(nonlinear_arith)
        requires x>=0real, d::variation(early)<=f;
    assert(y*d::variation(late)<=y*s) by(nonlinear_arith)
        requires y>=0real, d::variation(late)<=s;
}
}

verus! {
// Expand a uniform bit tape directly. At each level the next bit selects
// the lower or upper half of the remaining consecutive ticket numbers.
pub open spec fn size(bits:nat)->nat decreases bits {
    if bits==0 {1} else {2*size((bits-1) as nat)}
}

pub open spec fn bit_votes(bits:nat,base:nat,threshold:nat,pick:spec_fn(bool)->bool)->nat
    decreases bits,
{
    if bits==0 {if pick(base<threshold) {1} else {0}} else {
        let k=(bits-1) as nat;
        bit_votes(k,base,threshold,pick)+bit_votes(k,base+size(k),threshold,pick)
    }
}

pub open spec fn hits(base:nat,length:nat,threshold:nat)->nat {
    if threshold<=base {0} else if threshold>=base+length {length} else {(threshold-base) as nat}
}

pub proof fn bit_tally(bits:nat,base:nat,threshold:nat,pick:spec_fn(bool)->bool)
    ensures size(bits)>0,
        bit_votes(bits,base,threshold,pick) as int==
            laws::votes(pick(true),pick(false),hits(base,size(bits),threshold),size(bits)),
    decreases bits,
{
    if bits>0 {
        let k=(bits-1) as nat;
        bit_tally(k,base,threshold,pick);
        bit_tally(k,base+size(k),threshold,pick);
        assert(hits(base,size(bits),threshold)==
            hits(base,size(k),threshold)+hits(base+size(k),size(k),threshold));
    }
}

pub proof fn finite_midpoint(bits:nat,low:nat,mass:nat,high:nat,pick:spec_fn(bool)->bool)
    requires low<=mass<=high<=size(bits),
    ensures ({
        let diff=2*(bit_votes(bits,0,mass,pick) as int)-bit_votes(bits+1,0,low+high,pick) as int;
        let radius=if pick(true)==pick(false) {0} else {high as int-low as int};
        &&& size(bits+1)==2*size(bits)
        &&& -radius<=diff<=radius
        &&& (mass==low || mass==high) ==> (diff==radius || diff== -radius)
    }),
{
    bit_tally(bits,0,mass,pick);
    bit_tally(bits+1,0,low+high,pick);
    uniform(size(bits),mass,pick);
    uniform(size(bits+1),low+high,pick);
    midpoint_test(low,mass,high,size(bits),pick);
}
}

verus! {
pub open spec fn yes<V>(first:V,second:V,p:real,test:d::Test<V>)->real {
    (if test(first) {p} else {0real})+(if test(second) {1real-p} else {0real})
}

// With common within-mode histories the certificate is the actual
// statistical distance. Lower bound compares every fixed alternative
// with the same test at the two possible endpoints of the real law.
pub proof fn sharp<V>(first:V,second:V,low:real,p:real,high:real,alternative:real,test:d::Test<V>)
    requires 0real<=low<=p<=high<=1real, c::probability(alternative),
    ensures ({
        let mid=(low+high)/2real;
        let radius=if first==second {0real} else {(high-low)/2real};
        let gap=yes(first,second,p,test)-yes(first,second,mid,test);
        let selects_first=|v:V| v==first;
        let accepted=|z:real| yes(first,second,z,selects_first);
        &&& -radius<=gap<=radius
        &&& c::abs(accepted(low)-accepted(mid))==radius
        &&& c::abs(accepted(high)-accepted(mid))==radius
        &&& radius<=c::larger(c::abs(accepted(low)-accepted(alternative)),
                              c::abs(accepted(high)-accepted(alternative)))
    }),
{}
}

verus! {
// Public fair coin for completely unknown real ordering probability.
// Equal public error caps need not be the true conditional distances.
pub proof fn fair_coin<V>(early:laws::Bins<V>,late:laws::Bins<V>,p:real,epsilon:real,test:d::Test<V>)
    requires laws::qualified(early),laws::qualified(late),c::probability(p),c::probability(epsilon),
        d::variation(early)<=epsilon,d::variation(late)<=epsilon,
    ensures ({
        let actual=p*laws::rate(early,test,true)+(1real-p)*laws::rate(late,test,true);
        let simulated=(laws::rate(early,test,false)+laws::rate(late,test,false))/2real;
        let budget=(1real+epsilon)/2real;
        -budget<=actual-simulated<=budget
    }),
{
    let q=1real/2real;
    laws::mixture_bound(early,late,p,q,test);
    let f=d::variation(early);let s=d::variation(late);
    if p>=q {
        assert(p-q+q*f+(1real-p)*s <= (1real+epsilon)/2real) by(nonlinear_arith)
            requires q==1real/2real, q<=p<=1real, f<=epsilon, s<=epsilon, epsilon<=1real;
    } else {
        assert(q-p+p*f+(1real-q)*s <= (1real+epsilon)/2real) by(nonlinear_arith)
            requires q==1real/2real, 0real<=p<=q, f<=epsilon, s<=epsilon, epsilon<=1real;
    }
}
}
