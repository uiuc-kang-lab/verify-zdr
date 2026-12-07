//! Whole-reply simulation for arbitrary public Rust schedulers and Boolean tests.
use vstd::prelude::*;
use receipt_observer::{select,byte_at,Released,Selected};
use finite_receipt_program as finite;
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,effects::Hash,finite_oracle::{self as law,Law},offer,
    receipt_channel_hybrid::{self as wire,Packets,Cut},receipt_channel_trace::{self as channel,DriverView},
    receipt_attempts::{first,first_bound,origin},receipt_gate::Leakage,receipt_public_law::{self as public,Real},
    transcript::{self,History,Lane,Poll,Schedule}};
#[cfg(verus_keep_ghost)]
use receipt_observer::{releases,value_at};
#[cfg(verus_keep_ghost)]
use causal_receipt_driver as causal;

verus! {
#[derive(Clone,Copy)]
pub struct Ask {pub lane:u64,pub reverse:bool,pub bytes:usize,pub first_cut:u64}
pub struct Reply {pub lane:u64,pub reverse:bool,pub limit:usize,pub bytes:Vec<u8>}
impl Ask {
    pub open spec fn poll(self,cap:usize)->Poll {Poll{lane:(self.lane as nat,self.reverse),
        limit:if self.bytes<cap {self.bytes as nat} else {cap as nat}}}
}
impl Reply {
    pub open spec fn model(&self)->transcript::Output {transcript::Output{poll:Poll{lane:(self.lane as nat,self.reverse),limit:self.limit as nat},bytes:self.bytes@}}
}
pub open spec fn history(rows:Seq<Reply>)->History {rows.map_values(|r:Reply| r.model())}

// The callback's only inputs are its fixed auxiliary state (including public
// randomness) and poll metadata/full public replies. There is no bytecode.
pub trait Public {
    spec fn request(&self,h:History)->Option<Ask>;
    spec fn accept(&self,h:History)->bool;
    fn next(&self,h:&[Reply])->(a:Option<Ask>) ensures a==self.request(history(h@));
    fn decide(&self,h:&[Reply])->(b:bool) ensures b==self.accept(history(h@));
}
pub type Aux<'a,T> = (&'a T,usize);
pub open spec fn schedule<'a,T:Public>()->spec_fn(Aux<'a,T>)->Schedule {
    |x:Aux<'a,T>| |h:History| match x.0.request(h) {None=>None,Some(a)=>Some(a.poll(x.1))}
}
pub open spec fn policy<'a,T:Public>()->Cut<Aux<'a,T>> {
    |x:Aux<'a,T>,h:History,_:Lane,p:Packets| Leakage{request:p.request is Some,receipt:p.receipt is Some,
        written:match x.0.request(h) {None=>0nat,Some(a)=>a.first_cut as nat}}
}
pub open spec fn test<'a,T:Public>()->spec_fn(Aux<'a,T>,History)->bool {
    |x:Aux<'a,T>,h:History| x.0.accept(h)
}

pub open spec fn chunk(p:Packets,w:nat,s:nat,limit:nat)->Seq<u8> {
    Seq::new(finite::delivered(p,w,s,limit),|i:int| value_at(p,w,w,s+i as nat).unwrap())
}
pub open spec fn field_bytes(p:Packets,n:nat)->Seq<u8> {chunk(p,n,0,n)}

// This lemma is generic over cut and scheduler, including nonzero cursors and
// partially available frames. It identifies the value of every returned byte.
#[verifier::rlimit(35)]
pub proof fn wire_byte<A>(net:wire::Network<A>,cut:Cut<A>,h:History,ask:Poll,w:nat,i:nat)
    requires ({
        let p=wire::packets(net.1,ask.lane);
        wire::announced(net,cut,h,ask.lane).leak==Leakage{request:p.request is Some,receipt:p.receipt is Some,written:w}
    }),
    ensures ({
        let start=transcript::consumed(h,ask.lane);let p=wire::packets(net.1,ask.lane);
        let bytes=wire::wire_step(net,cut,h,ask).bytes;
        &&& bytes.len()==finite::delivered(p,w,start,ask.limit)
        &&& i<bytes.len() ==> value_at(p,w,w,start+i)==Some(bytes[i as int])
    }),
{
    let lane=ask.lane;let start=transcript::consumed(h,lane);let p=wire::packets(net.1,lane);
    let input=wire::announced(net,cut,h,lane);let raw=p.request.unwrap_or(Seq::empty());
    let req=confined_boundary::receipt_gate::request_prefix(input.leak,raw);
    let d=confined_boundary::receipt_demand::demand(input,start,ask.limit);
    let suffix=if d.hashes() {wire::fragment(p.receipt,d.lo,d.hi)} else {Seq::empty()};
    let bytes=d.request+d.header+suffix;let pos=start+i;
    assert(offer::word_bytes(raw.len() as u32).len()==4 && offer::word_bytes(32).len()==4);
    if d.header.len()>0 || d.hashes() {assert(req.len()==4+raw.len() && p.receipt is Some);}
    assert(bytes.len()==finite::delivered(p,w,start,ask.limit));
    if i<d.request.len() {
        assert(d.request[i as int]==req[pos as int]);
        if pos<4 {assert(req[pos as int]==offer::word_bytes(raw.len() as u32)[pos as int]);}
        else {assert(req[pos as int]==raw[pos-4]);}
    } else if i<d.request.len()+d.header.len() {
        assert(d.header[i-d.request.len()]==offer::word_bytes(32)[pos-4-raw.len()]);
    } else if i<bytes.len() {
        assert(p.receipt is Some && suffix[i-d.request.len()-d.header.len()]==p.receipt.unwrap()[pos-4-raw.len()]);
    }
}
pub proof fn wire_chunk<T:Public>(x:Aux<T>,trace:wire::Trace,h:History,poll:Poll,w:nat)
    requires w==match x.0.request(origin(h,poll.lane)) {Some(a)=>a.first_cut as nat,None=>0nat},
    ensures wire::wire_step((x,trace),policy(),h,poll).bytes==
        chunk(wire::packets(trace,poll.lane),w,transcript::consumed(h,poll.lane),poll.limit),
{
    let net=(x,trace);let pk=wire::packets(trace,poll.lane);let pos=transcript::consumed(h,poll.lane);
    let out=wire::wire_step(net,policy(),h,poll).bytes;
    wire_byte(net,policy(),h,poll,w,0);
    assert forall|j:int| 0<=j<out.len() implies out[j]==#[trigger] chunk(pk,w,pos,poll.limit)[j] by {
        wire_byte(net,policy(),h,poll,w,j as nat);
    }
    assert(out =~= chunk(pk,w,pos,poll.limit));
}

pub fn materialize(fields:&Selected,w:u64,start:u64,limit:usize)->(out:Vec<u8>)
    ensures out@==chunk(fields.model(),w as nat,start as nat,limit as nat),
{
    let length=finite::available(fields,w);
    let remaining=if start>=length {0} else {length-start};
    let n=if (remaining as u128)<limit as u128 {remaining as usize} else {limit};
    let mut bytes=Vec::new();
    while bytes.len()<n
        invariant bytes.len()<=n,n as nat==finite::delivered(fields.model(),w as nat,start as nat,limit as nat),
            bytes.len()>0 ==> start+bytes.len()<=length, n>0 ==> start+n<=length,
            forall|j:int| 0<=j<bytes.len() ==> #[trigger] bytes@[j]==chunk(fields.model(),w as nat,start as nat,limit as nat)[j],
        decreases n-bytes.len(),
    {
        let i=bytes.len();
        let v=byte_at(fields,w,w,start+i as u64);
        assert(v is Some);
        bytes.push(v.unwrap());
    }
    assert(bytes@ =~= chunk(fields.model(),w as nat,start as nat,limit as nat));
    bytes
}

pub fn cursor(rows:&[Reply],ask:&Ask)->(p:(usize,u64))
    ensures p.0<=rows.len(),p.0==first(history(rows@),(ask.lane as nat,ask.reverse)),
        p.1==if transcript::consumed(history(rows@),(ask.lane as nat,ask.reverse))<=u64::MAX {
            transcript::consumed(history(rows@),(ask.lane as nat,ask.reverse))} else {u64::MAX as nat},
{
    let mut i=0usize;let mut first_at=0usize;let mut amount=0u64;
    let ghost lane=(ask.lane as nat,ask.reverse);let ghost h=history(rows@);
    while i<rows.len()
        invariant i<=rows.len(),first_at<=i,h==history(rows@),h.len()==rows.len(),lane==(ask.lane as nat,ask.reverse),first_at==first(h.take(i as int),lane),
            amount==if transcript::consumed(h.take(i as int),lane)<=u64::MAX {transcript::consumed(h.take(i as int),lane)} else {u64::MAX as nat},
        decreases rows.len()-i,
    {
        if rows[i].lane==ask.lane && rows[i].reverse==ask.reverse {
            amount=amount.saturating_add(rows[i].bytes.len() as u64);
        } else if first_at==i {first_at+=1;}
        assert(h.take(i+1).drop_last() =~= h.take(i as int));
        i+=1;
    }
    assert(h.take(i as int) =~= h);
    (first_at,amount)
}
pub open spec fn dummy(ask:Ask,limit:usize,offset:u64)->finite::Read {
    finite::Read{session:ask.lane,reverse:ask.reverse,limit:limit as u64,offset,expected:None,
        first_cut:ask.first_cut,poll_before:0,yes:0,no:0}
}
pub proof fn stable_chunk(p:Packets,q:Packets,w:u64,start:u64,limit:usize,ask:Ask,closed:bool)
    requires causal::refines(p,q),closed ==> p==q,causal::ready(p,w as nat,start as nat,dummy(ask,limit,0),closed),
    ensures chunk(p,w as nat,start as nat,limit as nat)==chunk(q,w as nat,start as nat,limit as nat),
{
    let a=chunk(p,w as nat,start as nat,limit as nat);let b=chunk(q,w as nat,start as nat,limit as nat);
    causal::safe_read(p,q,w as nat,start as nat,dummy(ask,limit,0),closed);
    assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
        assert(a.len()<=limit);
        causal::safe_read(p,q,w as nat,start as nat,dummy(ask,limit,i as u64),closed);
    }
    assert(a =~= b);
}
pub proof fn clamp(p:Packets,w:u64,start:nat,cursor:u64,l:usize)
    requires cursor==if start<=u64::MAX {start} else {u64::MAX as nat},
    ensures chunk(p,w as nat,start,l as nat)==chunk(p,w as nat,cursor as nat,l as nat),
{
    if start>u64::MAX {
        assert(chunk(p,w as nat,start,l as nat) =~= Seq::empty());
        assert(chunk(p,w as nat,cursor as nat,l as nat) =~= Seq::empty());
    }
}

pub enum Step {Wait,Reply(Reply),Done(bool)}
pub open spec fn compatible<T:Public>(x:Aux<T>,r:Seq<channel::Release>,extra:Seq<channel::Release>,h:History,closed:bool)->bool {
    !closed || match schedule()(x)(h) {
        None=>true,Some(a)=>causal::projected(r)(a.lane)==causal::projected(r+extra)(a.lane),
    }
}
pub open spec fn must_wait<T:Public>(x:Aux<T>,r:Seq<channel::Release>,h:History,max:nat,closed:bool)->bool {
    h.len()<max && match x.0.request(h) {
        None=>false,Some(ask)=>{
            let lane=ask.poll(x.1).lane;let pk=causal::projected(r)(lane);
            let cut=match x.0.request(origin(h,lane)) {Some(a)=>a.first_cut as nat,None=>0nat};
            let limit=if ask.bytes<x.1 {ask.bytes} else {x.1};
            !causal::ready(pk,cut,transcript::consumed(h,lane),dummy(ask,limit,0),closed)
        }
    }
}
// A true close flag means that the next selected lane will keep its current
// first fields. Waiting makes no observation available to the public callback.
pub fn poll<T:Public>(public:&T,h:&[Reply],outputs:&[Released],max_polls:usize,byte_cap:usize,closed:bool)->(step:Step)
    ensures ({
        let x=(public,byte_cap);let old=history(h@);let r=releases(outputs@);
        &&& (step is Wait)==must_wait(x,r,old,max_polls as nat,closed)
        &&& match step {
            Step::Done(b)=> (h.len()>=max_polls || schedule()(x)(old) is None) && b==public.accept(old),
            Step::Wait=> !closed && h.len()<max_polls && schedule()(x)(old) is Some,
            Step::Reply(reply)=> h.len()<max_polls && schedule()(x)(old)==Some(reply.model().poll) &&
                (forall|extra:Seq<channel::Release>| #[trigger] compatible(x,r,extra,old,closed) ==>
                    reply.model()==wire::wire_step((x,channel::readouts(r+extra)),policy(),old,reply.model().poll)),
        }
    }),
{
    if h.len()>=max_polls {return Step::Done(public.decide(h));}
    let ask=match public.next(h) {None=>return Step::Done(public.decide(h)),Some(a)=>a};
    let limit=if ask.bytes<byte_cap {ask.bytes} else {byte_cap};
    let (index,start)=cursor(h,&ask);
    let prefix=&h[0..index];
    let ghost old=history(h@);let ghost lane=ask.poll(byte_cap).lane;
    assert(prefix@ =~= h@.take(index as int));
    assert(history(prefix@) =~= origin(old,lane));
    let w=match public.next(prefix) {None=>0,Some(original)=>original.first_cut};
    let fields=select(outputs,ask.lane,ask.reverse);
    let size=finite::available(&fields,w);
    let remaining=if size>start {size-start} else {0};
    let count=if (remaining as u128)<limit as u128 {remaining as usize} else {limit};
    proof {
        clamp(fields.model(),w,transcript::consumed(old,lane),start,limit);
        assert(finite::delivered(fields.model(),w as nat,transcript::consumed(old,lane),limit as nat)==count);
    }
    if !closed && (fields.raw.is_none() || fields.frame.is_none()) && count<limit &&
            (start as u128)+(count as u128)<w as u128 {return Step::Wait;}
    let bytes=materialize(&fields,w,start,limit);
    let reply=Reply{lane:ask.lane,reverse:ask.reverse,limit,bytes};
    let ghost x=(public,byte_cap);let ghost r=releases(outputs@);
    assert forall|extra:Seq<channel::Release>| #[trigger] compatible(x,r,extra,old,closed) implies
        reply.model()==wire::wire_step((x,channel::readouts(r+extra)),policy(),old,reply.model().poll) by {
        causal::later_fields(r,extra,lane);
        let later=causal::projected(r+extra)(lane);
        stable_chunk(fields.model(),later,w,start,limit,ask,closed);
        clamp(later,w,transcript::consumed(old,lane),start,limit);
        wire_chunk(x,channel::readouts(r+extra),old,reply.model().poll,w as nat);
    }
    Step::Reply(reply)
}

pub struct Observation {pub replies:Vec<Reply>,pub guess:bool}
pub fn complete<T:Public>(public:&T,outputs:&[Released],max_polls:usize,byte_cap:usize,complement:bool)->(out:Observation)
    ensures ({
        let r=releases(outputs@);let x=(public,byte_cap);
        let end=wire::replay((x,channel::readouts(r)),policy(),schedule()(x),Seq::empty(),max_polls as nat);
        &&& history(out.replies@)==end && end.len()<=max_polls
        &&& out.guess==(complement!=channel::driver_test(policy(),schedule(),test(),max_polls as nat)((x,r)))
    }),
{
    let mut rows=Vec::<Reply>::new();
    let ghost r=releases(outputs@);let ghost x=(public,byte_cap);
    let ghost net=(x,channel::readouts(r));
    let ghost end=wire::replay(net,policy(),schedule()(x),Seq::empty(),max_polls as nat);
    assert(history(rows@) =~= Seq::empty());
    loop
        invariant rows.len()<=max_polls,r==releases(outputs@),x==(public,byte_cap),net==(x,channel::readouts(r)),
            end==wire::replay(net,policy(),schedule()(x),Seq::empty(),max_polls as nat),
            end==wire::replay(net,policy(),schedule()(x),history(rows@),(max_polls-rows.len()) as nat),
        decreases max_polls-rows.len()+1,
    {
        match poll(public,&rows,outputs,max_polls,byte_cap,true) {
            Step::Done(b)=>{assert(end==history(rows@));return Observation{replies:rows,guess:complement!=b};}
            Step::Wait=>{assert(false);unreachable!()}
            Step::Reply(o)=>{
                let ghost h=history(rows@);
                assert(r+Seq::empty() =~= r);
                assert(compatible(x,r,Seq::empty(),h,true));
                let ghost next=o.model();
                assert(next==wire::wire_step(net,policy(),h,next.poll));
                rows.push(o);
                assert(history(rows@) =~= h.push(next));
            }
        }
    }
}
pub open spec fn horizon(maximum:nat,cap:nat)->nat {
    if maximum*cap<u64::MAX {maximum*cap} else {u64::MAX as nat}
}
pub proof fn exposure(s:nat,earlier:nat,maximum:nat,cap:nat,limit:nat)
    requires earlier<maximum,s<=earlier*cap,limit<=cap,
    ensures s+limit<=horizon(maximum,cap) || horizon(maximum,cap)==u64::MAX as nat,
{
    assert((earlier+1)*cap==earlier*cap+cap) by(nonlinear_arith);
    vstd::arithmetic::mul::lemma_mul_inequality((earlier+1) as int,maximum as int,cap as int);
}
pub open spec fn shared(a:wire::Trace,b:wire::Trace,limit:nat)->bool {
    forall|l:Lane| #[trigger] field_bytes(wire::packets(a,l),limit)==field_bytes(wire::packets(b,l),limit)
}
// A public write cut followed by a poll is an ordinary subrange of the
// assembled available wire prefix; cuts themselves need no cryptographic loss.
pub proof fn slice_prefix(pk:Packets,w:nat,s:nat,k:nat,max:nat)
    requires s+k<=max || w<=max && max==u64::MAX as nat,
    ensures ({
        let prefix=field_bytes(pk,max);
        let cap=if w<prefix.len() {w} else {prefix.len()};
        let lo=if s<cap {s} else {cap};
        let hi=if s+k<cap {s+k} else {cap};
        chunk(pk,w,s,k)==prefix.subrange(lo as int,hi as int)
    }),
{
    let prefix=field_bytes(pk,max);
    let cap=if w<prefix.len() {w} else {prefix.len()};
    let lo=if s<cap {s} else {cap};let hi=if s+k<cap {s+k} else {cap};
    let out=chunk(pk,w,s,k);
    assert(out.len()==hi-lo);
    assert forall|i:int| 0<=i<out.len() implies out[i]==#[trigger] prefix.subrange(lo as int,hi as int)[i] by {
        assert(lo==s && s+i<w && s+i<max);
        assert(value_at(pk,w,w,s+i as nat)==value_at(pk,max,max,s+i as nat));
    }
    assert(out =~= prefix.subrange(lo as int,hi as int));
}
pub proof fn paired<T:Public>(x:Aux<T>,a:wire::Trace,b:wire::Trace,h:History,fuel:nat,n:nat)
    requires h.len()+fuel<=n,shared(a,b,horizon(n,x.1 as nat)),
        forall|l:Lane| #[trigger] transcript::consumed(h,l)<=h.len()*(x.1 as nat),
    ensures wire::replay((x,a),policy(),schedule()(x),h,fuel)==wire::replay((x,b),policy(),schedule()(x),h,fuel),
    decreases fuel,
{
    if fuel>0 {if let Some(ask)=x.0.request(h) {
        let poll=ask.poll(x.1);let l=poll.lane;let s=transcript::consumed(h,l);
        let w=match x.0.request(origin(h,l)) {Some(f)=>f.first_cut as nat,None=>0nat};
        let ax=wire::packets(a,l);let bx=wire::packets(b,l);
        let max=horizon(n,x.1 as nat);let cap=x.1 as nat;
        assert((h.len()+1)*cap==h.len()*cap+cap) by(nonlinear_arith);
        exposure(s,h.len(),n,cap,poll.limit);
        slice_prefix(ax,w,s,poll.limit,max);slice_prefix(bx,w,s,poll.limit,max);
        assert(field_bytes(ax,max)==field_bytes(bx,max));
        wire_chunk(x,a,h,poll,w);wire_chunk(x,b,h,poll,w);
        let out=wire::wire_step((x,a),policy(),h,poll);
        assert(out==wire::wire_step((x,b),policy(),h,poll));
        let next=h.push(out);
        assert(next.drop_last() =~= h);
        assert forall|k:Lane| #[trigger] transcript::consumed(next,k)<=next.len()*cap by {
            assert(transcript::consumed(h,k)<=h.len()*cap);
            assert(out.bytes.len()<=poll.limit);
        }
        paired(x,a,b,next,(fuel-1) as nat,n);
    }}
}
pub proof fn identical_history<T:Public>(x:Aux<T>,a:wire::Trace,b:wire::Trace,n:nat)
    requires shared(a,b,horizon(n,x.1 as nat)),
    ensures wire::replay((x,a),policy(),schedule()(x),Seq::empty(),n)==wire::replay((x,b),policy(),schedule()(x),Seq::empty(),n),
{
    paired(x,a,b,Seq::empty(),n,n);
}

pub struct Pair<'a,T:Public,S:Transport> {pub source:Real<S,Aux<'a,T>>,pub output:Seq<channel::Release>}
impl<'a,T:Public,S:Transport> Pair<'a,T,S> {
    pub open spec fn game(self)->DriverView<Aux<'a,T>> {(self.source.0,self.output)}
    pub open spec fn observed<D:Hash>(self,n:nat)->wire::Trace {
        let x=self.source.0;
        let h=transcript::run(confined_boundary::receipt_experiment::real_stream(self.source.1),
            schedule()(x),Seq::empty(),n);
        channel::collected::<S,D>(self.source.1,h)
    }
    pub open spec fn matches<D:Hash>(self,n:nat)->bool {
        shared(self.observed::<D>(n),channel::readouts(self.output),horizon(n,self.source.0.1 as nat))
    }
}
pub open spec fn sources<'a,T:Public,S:Transport>(xs:Law<Pair<'a,T,S>>)->Law<Real<S,Aux<'a,T>>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {sources(xs.drop_last()).push((xs.last().0.source,xs.last().1))}
}
pub open spec fn games<'a,T:Public,S:Transport>(xs:Law<Pair<'a,T,S>>)->Law<DriverView<Aux<'a,T>>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {games(xs.drop_last()).push((xs.last().0.game(),xs.last().1))}
}
pub open spec fn mismatches<'a,T:Public,S:Transport,D:Hash>(xs:Law<Pair<'a,T,S>>,n:nat)->nat {
    law::expectation(xs,|r:Pair<'a,T,S>| if r.matches::<D>(n) {0nat} else {1nat})
}
pub open spec fn pass<'a,T:Public,S:Transport>(xs:Law<Pair<'a,T,S>>,n:nat)->nat {
    wire::wins(games(xs),channel::driver_test(policy(),schedule(),test(),n))
}
pub open spec fn packet_count<'a,T:Public,S:Transport,D:Hash>(xs:Law<Pair<'a,T,S>>,n:nat)->nat {
    let s=channel::samples::<S,D,Aux<T>>(sources(xs),schedule(),n);
    wire::wins(wire::public_law(s),wire::public_test(policy(),schedule(),test(),n))
}
pub proof fn count_pairs<'a,T:Public,S:Transport,D:Hash>(xs:Law<Pair<'a,T,S>>,n:nat)
    ensures law::weight(sources(xs))==law::weight(xs),law::weight(games(xs))==law::weight(xs),
        wire::gap(packet_count::<T,S,D>(xs,n),pass(xs,n))<=mismatches::<T,S,D>(xs,n),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();let (x,w)=xs.last();
        count_pairs::<T,S,D>(prev,n);
        assert(sources(xs).drop_last() =~= sources(prev));
        assert(games(xs).drop_last() =~= games(prev));
        let ps=channel::samples::<S,D,Aux<T>>(sources(xs),schedule(),n);
        let prior=channel::samples::<S,D,Aux<T>>(sources(prev),schedule(),n);
        assert(ps.drop_last() =~= prior);
        let pp=wire::public_law(ps);
        assert(pp.drop_last() =~= wire::public_law(prior));
        let a=x.observed::<D>(n);let b=channel::readouts(x.output);
        if x.matches::<D>(n) {identical_history(x.source.0,a,b,n);}
        assert(pp.last()==((x.source.0,a),w));
    }
}
pub open spec fn cuts<'a,T:Public,S:Transport,D:Hash>(xs:Law<Pair<'a,T,S>>,n:nat)->nat {
    wire::counts::<S,D,Aux<T>>(channel::samples::<S,D,Aux<T>>(sources(xs),schedule(),n),policy(),schedule(),test(),n).cuts
}
pub open spec fn acceptance<'a,T:Public,S:Transport>(xs:Law<Pair<'a,T,S>>,n:nat)->nat {
    law::expectation(sources(xs),public::source_test(schedule(),test(),n))
}
pub proof fn application<'a,T:Public,S:Transport,D:Hash>(left:Law<Pair<'a,T,S>>,right:Law<Pair<'a,T,S>>,
    maximum:usize,digest:spec_fn(Seq<u8>)->[u8;32],eps:nat)
    requires channel::reached::<S,D,Aux<T>>(sources(left),schedule(),maximum as nat,digest),
        channel::reached::<S,D,Aux<T>>(sources(right),schedule(),maximum as nat,digest),
        law::weight(left)==law::weight(right),
        ({
            let n=maximum as nat;let w=law::weight(left);
            let normal=wire::guess(pass(left,n),pass(right,n),w);
            let comp=wire::guess(pass(right,n),pass(left,n),w);
            normal<=comp+2*eps && comp<=normal+2*eps
        }),
    ensures ({
        let n=maximum as nat;
        wire::gap(acceptance(left,n),acceptance(right,n))<=cuts::<T,S,D>(left,n)+cuts::<T,S,D>(right,n)
            +mismatches::<T,S,D>(left,n)+eps+mismatches::<T,S,D>(right,n)
    }),
{
    let n=maximum as nat;
    count_pairs::<T,S,D>(left,n);count_pairs::<T,S,D>(right,n);
    channel::application_test_bound::<S,D,Aux<T>>(sources(left),sources(right),games(left),games(right),
        policy(),schedule(),test(),n,digest,eps);
}
// Lift equality of public release prefixes all the way to the complete history
// of the monitored source, including the exact bytes of its partial writes.
pub proof fn source_history<T:Public,S:Transport,D:Hash>(x:Aux<T>,s:confined_boundary::receipt_experiment::Source<S>,
    outputs:Seq<channel::Release>,n:nat,digest:spec_fn(Seq<u8>)->[u8;32])
    requires confined_boundary::receipt_experiment::admissible::<S,D>(s,schedule()(x),Seq::empty(),n,digest),
        ({
            let h=transcript::run(confined_boundary::receipt_experiment::real_stream(s),schedule()(x),Seq::empty(),n);
            let trace=channel::collected::<S,D>(s,h);
            let sample=wire::Sample{source:s,network:(x,trace)};
            &&& shared(trace,channel::readouts(outputs),horizon(n,x.1 as nat))
            &&& wire::first::<S,D,Aux<T>>(sample,policy(),schedule()(x),Seq::empty(),n)!=Some(wire::Miss::Cut)
        }),
    ensures transcript::run(confined_boundary::receipt_experiment::real_stream(s),schedule()(x),Seq::empty(),n)
        ==wire::replay((x,channel::readouts(outputs)),policy(),schedule()(x),Seq::empty(),n),
{
    let h=transcript::run(confined_boundary::receipt_experiment::real_stream(s),schedule()(x),Seq::empty(),n);
    let trace=channel::collected::<S,D>(s,h);
    let sample=wire::Sample{source:s,network:(x,trace)};
    channel::only_cut::<S,D,Aux<T>>(s,x,policy(),schedule()(x),Seq::empty(),n);
    wire::same_run::<S,D,Aux<T>>(sample,policy(),schedule()(x),Seq::empty(),n,digest);
    identical_history(x,trace,channel::readouts(outputs),n);
}

pub fn monitored_run<T:Public,S:Transport,D:Hash>(public:&T,outputs:&[Released],max_polls:usize,byte_cap:usize,
    complement:bool,Ghost(source):Ghost<confined_boundary::receipt_experiment::Source<S>>,
    Ghost(digest):Ghost<spec_fn(Seq<u8>)->[u8;32]>)->(out:Observation)
    requires ({
        let x=(public,byte_cap);let n=max_polls as nat;
        let h=transcript::run(confined_boundary::receipt_experiment::real_stream(source),schedule()(x),Seq::empty(),n);
        let trace=channel::collected::<S,D>(source,h);let sample=wire::Sample{source,network:(x,trace)};
        &&& confined_boundary::receipt_experiment::admissible::<S,D>(source,schedule()(x),Seq::empty(),n,digest)
        &&& shared(trace,channel::readouts(releases(outputs@)),horizon(n,byte_cap as nat))
        &&& wire::first::<S,D,Aux<T>>(sample,policy(),schedule()(x),Seq::empty(),n)!=Some(wire::Miss::Cut)
    }),
    ensures ({
        let h=transcript::run(confined_boundary::receipt_experiment::real_stream(source),schedule()((public,byte_cap)),Seq::empty(),max_polls as nat);
        &&& history(out.replies@)==h && out.guess==(complement!=public.accept(h))
    }),
{
    proof {source_history::<T,S,D>((public,byte_cap),source,releases(outputs@),max_polls as nat,digest);}
    complete(public,outputs,max_polls,byte_cap,complement)
}

// An ordinary callback example whose branch and guess depend on every byte of
// its input. The generic simulator and reduction do not depend on this choice.
pub struct FoldTest {pub seed:u8,pub target:u8,pub steps:usize,pub limit:usize,pub announced:u64}
pub open spec fn fold(bytes:Seq<u8>,seed:u8)->u8 decreases bytes.len() {
    if bytes.len()==0 {seed} else {fold(bytes.drop_last(),seed)^bytes.last()}
}
pub open spec fn summary(h:History,seed:u8)->u8 decreases h.len() {
    if h.len()==0 {seed} else {fold(h.last().bytes,summary(h.drop_last(),seed))}
}
fn fold_bytes(v:&[u8],seed:u8)->(b:u8)
    ensures b==fold(v@,seed),
{
    let mut acc=seed;let mut i=0usize;
    while i<v.len() invariant i<=v.len(),acc==fold(v@.take(i as int),seed), decreases v.len()-i,
    {
        assert(v@.take(i+1).drop_last() =~= v@.take(i as int));
        acc^=v[i];i+=1;
    }
    assert(v@.take(i as int) =~= v@);
    acc
}
fn fold_history(rows:&[Reply],seed:u8)->(b:u8)
    ensures b==summary(history(rows@),seed),
{
    let ghost h=history(rows@);
    let mut acc=seed;let mut i=0usize;
    while i<rows.len() invariant h==history(rows@),h.len()==rows.len(),i<=rows.len(),
        acc==summary(h.take(i as int),seed), decreases rows.len()-i,
    {
        assert(h.take(i+1).drop_last() =~= h.take(i as int));
        acc=fold_bytes(&rows[i].bytes,acc);i+=1;
    }
    assert(h.take(i as int) =~= h);
    acc
}
impl Public for FoldTest {
    open spec fn request(&self,h:History)->Option<Ask> {
        if h.len()>=self.steps {None} else {
            let a=summary(h,self.seed);Some(Ask{lane:if a&1==0 {3} else {5},
                reverse:a&2!=0,bytes:self.limit,first_cut:self.announced})
        }
    }
    open spec fn accept(&self,h:History)->bool {summary(h,self.seed)==self.target}
    fn next(&self,h:&[Reply])->(a:Option<Ask>) {
        if h.len()>=self.steps {None} else {let a=fold_history(h,self.seed);
            Some(Ask{lane:if a&1==0 {3} else {5},reverse:a&2!=0,bytes:self.limit,first_cut:self.announced})}
    }
    fn decide(&self,h:&[Reply])->(b:bool) {fold_history(h,self.seed)==self.target}
}
}
