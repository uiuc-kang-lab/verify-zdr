//! Executable public postprocessing of a completed channel-output trace.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,effects::Hash,finite_oracle::{self as dist,Law},
    offer,receipt_channel_hybrid::{self as wire,Cut,Packets},receipt_channel_trace::{self as channel,Release,DriverView},
    receipt_gate::Leakage,receipt_public_law::{self as public,Real},transcript::{self,History,Lane,Poll,Schedule}};

verus! {
pub enum Released<'a> {
    Request{session:u64,reverse:bool,counter:[u8;8],raw:&'a [u8],frame:&'a [u8]},
    Receipt{session:u64,reverse:bool,frame:&'a [u8]},
}
impl<'a> Released<'a> {
    pub open spec fn model(self)->Release {
        match self {
            Self::Request{session,reverse,counter,raw,frame}=>Release::InitSend{
                lane:(session as nat,reverse),counter,ciphertext:raw@,frame:frame@},
            Self::Receipt{session,reverse,frame}=>Release::ClientReceipt{lane:(session as nat,reverse),frame:frame@},
        }
    }
}
pub open spec fn releases(xs:Seq<Released>)->Seq<Release> {xs.map_values(|x:Released| x.model())}

pub struct Probe {pub session:u64,pub limit:u64,pub offset:u64,pub value:u8}
pub struct Config {
    pub first:Probe,pub on_hit:Probe,pub on_miss:Probe,
    pub first_written:u64,pub second_written:u64,
}
impl Probe {
    pub open spec fn poll(self,reverse:bool)->Poll {
        Poll{lane:(self.session as nat,reverse),limit:self.limit as nat}
    }
    pub open spec fn accepts(self,bytes:Seq<u8>)->bool {
        self.offset<bytes.len() && bytes[self.offset as int]==self.value
    }
}
pub open spec fn policy()->Cut<Config> {
    |c:Config,_:History,l:Lane,p:Packets| Leakage{request:p.request is Some,receipt:p.receipt is Some,
        written:if l.1 {c.second_written as nat} else {c.first_written as nat}}
}
pub open spec fn route(c:Config,h:History)->Probe {
    if c.first.accepts(h[0].bytes) {c.on_hit} else {c.on_miss}
}
pub open spec fn schedule()->spec_fn(Config)->Schedule {
    |c:Config| |h:History| if h.len()==0 {Some(c.first.poll(false))} else if h.len()==1 {
        Some(route(c,h).poll(true))} else {None}
}
pub open spec fn observer()->spec_fn(Config,History)->bool {
    |c:Config,h:History| h.len()==2 && route(c,h).accepts(h[1].bytes)
}

pub struct Selected<'a> {pub raw:Option<&'a [u8]>,pub frame:Option<&'a [u8]>}
impl<'a> Selected<'a> {
    pub open spec fn model(self)->Packets {Packets{
        request:match self.raw {Some(s)=>Some(s@),None=>None},
        receipt:match self.frame {Some(s)=>Some(s@),None=>None},
    }}
}

/// One linear scan. Return references to the first two relevant outputs.
pub fn select<'a>(outputs:&[Released<'a>],session:u64,reverse:bool)->(p:Selected<'a>)
    ensures p.model()==wire::packets(channel::readouts(releases(outputs@)),(session as nat,reverse)),
{
    let mut p=Selected{raw:None,frame:None};
    let mut i=0usize;
    assert(releases(outputs@.take(0)) =~= Seq::empty());
    while i<outputs.len()
        invariant i<=outputs.len(),
            p.model()==wire::packets(channel::readouts(releases(outputs@.take(i as int))),(session as nat,reverse)),
        decreases outputs.len()-i,
    {
        let ghost before=releases(outputs@.take(i as int));
        let ghost after=releases(outputs@.take(i+1));
        assert(after =~= before.push(outputs@[i as int].model()));
        assert(after.drop_last() =~= before);
        let ghost projected=channel::readouts(after);
        assert(projected.drop_last() =~= channel::readouts(before));
        match &outputs[i] {
            Released::Request{session:id,reverse:dir,counter:_,raw,frame:_}=>{
                if *id==session && *dir==reverse && p.raw.is_none() {p.raw=Some(*raw);}
            }
            Released::Receipt{session:id,reverse:dir,frame}=>{
                if *id==session && *dir==reverse && p.frame.is_none() {p.frame=Some(*frame);}
            }
        }
        i+=1;
    }
    assert(outputs@.take(i as int) =~= outputs@);
    p
}

// Absolute byte lookup. Subtractions avoid forming 4 + raw.len() in usize.
pub open spec fn value_at(p:Packets,w:nat,limit:nat,i:nat)->Option<u8> {
    let raw=p.request.unwrap_or(Seq::empty());
    if p.request is None || i>=w || i>=limit {None}
    else if i<4 {Some(offer::word_bytes(raw.len() as u32)[i as int])}
    else if i<4+raw.len() {Some(raw[i-4])}
    else if p.receipt is None || i>=4+raw.len()+36 {None}
    else {
        let j=i-4-raw.len();
        if j<4 {Some(offer::word_bytes(32)[j])}
        else if j<p.receipt.unwrap().len() {Some(p.receipt.unwrap()[j])} else {None}
    }
}
pub fn byte_at(p:&Selected,w:u64,limit:u64,i:u64)->(v:Option<u8>)
    ensures v==value_at(p.model(),w as nat,limit as nat,i as nat),
{
    if i>=w || i>=limit {return None;}
    let raw=match p.raw {Some(raw)=>raw,None=>return None};
    if i<4 {
        let n=raw.len() as u32;
        return Some(match i {0=>(n>>24) as u8,1=>(n>>16) as u8,2=>(n>>8) as u8,_=>n as u8});
    }
    let offset=i-4;
    if (offset as u128)<raw.len() as u128 {return Some(raw[offset as usize]);}
    let pos=offset-raw.len() as u64;
    let frame=match p.frame {Some(frame)=>frame,None=>return None};
    if pos<4 {
        assert(offer::word_bytes(32) =~= seq![0u8,0,0,32]) by (compute);
        assert(pos==0 || pos==1 || pos==2 || pos==3);
        return Some(if pos==3 {32} else {0});
    }
    if pos<36 && (pos as u128)<frame.len() as u128 {Some(frame[pos as usize])} else {None}
}

// The abstract packet test generates the fixed header (also for a partial one)
// and takes digest bytes directly from the released frame after byte four.
pub proof fn poll_value(c:Config,trace:wire::Trace,h:History,p:Probe,d:bool)
    requires transcript::consumed(h,p.poll(d).lane)==0,
    ensures ({
        let pk=wire::packets(trace,p.poll(d).lane);
        let bytes=wire::wire_step((c,trace),policy(),h,p.poll(d)).bytes;
        value_at(pk,if d {c.second_written as nat} else {c.first_written as nat},p.limit as nat,p.offset as nat)
            == if p.offset<bytes.len() {Some(bytes[p.offset as int])} else {None}
    }),
{
    let lane=p.poll(d).lane;let net=(c,trace);
    let pk=wire::packets(trace,lane);
    let local=wire::announced(net,policy(),h,lane);
    let dem=confined_boundary::receipt_demand::demand(local,0,p.limit as nat);
    let raw=pk.request.unwrap_or(Seq::empty());
    let req=confined_boundary::receipt_gate::request_prefix(local.leak,raw);
    let cnt=confined_boundary::receipt_gate::receipt_count(local.leak,raw);
    assert(offer::word_bytes(raw.len() as u32).len()==4);
    assert(offer::word_bytes(32).len()==4);
    assert(dem.lo==0);
    let i=p.offset as int;
    if i<dem.request.len() {
        assert(dem.request[i]==req[i]);
        if i<4 {assert(req[i]==offer::word_bytes(raw.len() as u32)[i]);}
        else {assert(req[i]==raw[i-4]);}
    } else if i<dem.request.len()+dem.header.len() {
        assert(cnt>0 && dem.request.len()==4+raw.len());
        assert(dem.header[i-dem.request.len()]==offer::word_bytes(32)[i-dem.request.len()]);
    } else if dem.hashes() {
        assert(pk.receipt is Some && dem.request.len()==4+raw.len() && dem.header.len()==4);
    }
}
pub open spec fn decision(c:Config,trace:wire::Trace,p:Probe,d:bool)->bool {
    value_at(wire::packets(trace,p.poll(d).lane),if d {c.second_written as nat} else {c.first_written as nat},
        p.limit as nat,p.offset as nat)==Some(p.value)
}
pub open spec fn evaluate(c:Config,trace:wire::Trace)->bool {
    let second=if decision(c,trace,c.first,false) {c.on_hit} else {c.on_miss};
    decision(c,trace,second,true)
}
pub proof fn same_test(c:Config,trace:wire::Trace)
    ensures evaluate(c,trace)==wire::public_test(policy(),schedule(),observer(),2)((c,trace)),
{
    let h=Seq::empty();
    let a=wire::wire_step((c,trace),policy(),h,c.first.poll(false));
    let next=h.push(a);
    poll_value(c,trace,h,c.first,false);
    assert(decision(c,trace,c.first,false)==c.first.accepts(a.bytes));
    let b=route(c,next);
    assert(next.drop_last() =~= h);
    assert(next.last().poll.lane!=b.poll(true).lane);
    reveal_with_fuel(transcript::consumed,2);
    assert(transcript::consumed(next,b.poll(true).lane)==0);
    poll_value(c,trace,next,b,true);
    let last=next.push(wire::wire_step((c,trace),policy(),next,b.poll(true)));
    assert(route(c,last)==b);
    reveal_with_fuel(wire::replay,3);
}
pub fn guess(outputs:&[Released],c:&Config,complement:bool)->(b:bool)
    ensures b==(complement!=evaluate(*c,channel::readouts(releases(outputs@)))),
{
    let first=select(outputs,c.first.session,false);
    let v=byte_at(&first,c.first_written,c.first.limit,c.first.offset);
    let next=if v==Some(c.first.value) {&c.on_hit} else {&c.on_miss};
    let second=select(outputs,next.session,true);
    let v=byte_at(&second,c.second_written,next.limit,next.offset);
    complement!=(v==Some(next.value))
}
// Sufficient field agreement for one probe. In particular the native and game
// digest contents are irrelevant until the write and poll both reach that byte.
pub open spec fn agrees(a:Packets,b:Packets,w:nat,l:nat,i:nat)->bool {
    if i>=w || i>=l {true} else {
        &&& (a.request is Some)==(b.request is Some)
        &&& a.request is Some ==> ({
            let x=a.request.unwrap();let y=b.request.unwrap();
            &&& x.len()==y.len()
            &&& 4<=i<4+x.len() ==> x[i-4]==y[i-4]
            &&& 4+x.len()<=i<4+x.len()+36 ==> ({
                let j=i-4-x.len();
                &&& (a.receipt is Some)==(b.receipt is Some)
                &&& a.receipt is Some && j>=4 ==> ({
                    let r=a.receipt.unwrap();let s=b.receipt.unwrap();
                    (j<r.len())==(j<s.len()) && (j<r.len() ==> r[j]==s[j])
                })
            })
        })
    }
}
pub proof fn matched_value(a:Packets,b:Packets,w:nat,l:nat,i:nat)
    requires agrees(a,b,w,l,i),
    ensures value_at(a,w,l,i)==value_at(b,w,l,i),
{}

pub open spec fn match_probe(c:Config,a:wire::Trace,b:wire::Trace,p:Probe,d:bool)->bool {
    agrees(wire::packets(a,p.poll(d).lane),wire::packets(b,p.poll(d).lane),
        if d {c.second_written as nat} else {c.first_written as nat},p.limit as nat,p.offset as nat)
}
pub open spec fn matched(c:Config,a:wire::Trace,b:wire::Trace)->bool {
    let next=if decision(c,a,c.first,false) {c.on_hit} else {c.on_miss};
    match_probe(c,a,b,c.first,false) && match_probe(c,a,b,next,true)
}
pub proof fn matched_decision(c:Config,a:wire::Trace,b:wire::Trace)
    requires matched(c,a,b),
    ensures evaluate(c,a)==evaluate(c,b),
{
    let p=c.first;
    matched_value(wire::packets(a,p.poll(false).lane),wire::packets(b,p.poll(false).lane),
        c.first_written as nat,p.limit as nat,p.offset as nat);
    assert(decision(c,a,c.first,false)==decision(c,b,c.first,false));
    let q=if decision(c,a,c.first,false) {c.on_hit} else {c.on_miss};
    matched_value(wire::packets(a,q.poll(true).lane),wire::packets(b,q.poll(true).lane),
        c.second_written as nat,q.limit as nat,q.offset as nat);
}

pub open spec fn game_accept()->spec_fn(DriverView<Config>)->bool {
    |v:DriverView<Config>| evaluate(v.0,channel::readouts(v.1))
}
pub struct Pair<'a,T:Transport> {
    pub real:Real<T,Config>,pub output:Seq<Released<'a>>,
}
impl<'a,T:Transport> Pair<'a,T> {
    pub open spec fn game(self)->DriverView<Config> {(self.real.0,releases(self.output))}
    pub open spec fn trace<D:Hash>(self)->wire::Trace {
        let h=transcript::run(confined_boundary::receipt_experiment::real_stream(self.real.1),
            schedule()(self.real.0),Seq::empty(),2);
        channel::collected::<T,D>(self.real.1,h)
    }
    pub open spec fn conforms<D:Hash>(self)->bool {
        matched(self.real.0,self.trace::<D>(),channel::readouts(releases(self.output)))
    }
}
pub open spec fn sources<'a,T:Transport>(xs:Law<Pair<'a,T>>)->Law<Real<T,Config>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {sources(xs.drop_last()).push((xs.last().0.real,xs.last().1))}
}
pub open spec fn games<'a,T:Transport>(xs:Law<Pair<'a,T>>)->Law<DriverView<Config>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {games(xs.drop_last()).push((xs.last().0.game(),xs.last().1))}
}
pub open spec fn mismatches<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>)->nat {
    dist::expectation(xs,|x:Pair<'a,T>| if x.conforms::<D>() {0nat} else {1nat})
}
pub open spec fn pass<'a,T:Transport>(xs:Law<Pair<'a,T>>)->nat {
    wire::wins(games(xs),game_accept())
}
pub open spec fn packet_count<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>)->nat {
    let s=channel::samples::<T,D,Config>(sources(xs),schedule(),2);
    wire::wins(wire::public_law(s),wire::public_test(policy(),schedule(),observer(),2))
}
pub proof fn count_pairs<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>)
    ensures dist::weight(sources(xs))==dist::weight(xs),dist::weight(games(xs))==dist::weight(xs),
        pass(xs)==wire::wins(games(xs),channel::driver_test(policy(),schedule(),observer(),2)),
        wire::gap(packet_count::<T,D>(xs),pass(xs))<=mismatches::<T,D>(xs),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();let (x,w)=xs.last();
        count_pairs::<T,D>(prev);
        assert(sources(xs).drop_last() =~= sources(prev));
        assert(games(xs).drop_last() =~= games(prev));
        let ps=channel::samples::<T,D,Config>(sources(xs),schedule(),2);
        let prior=channel::samples::<T,D,Config>(sources(prev),schedule(),2);
        assert(ps.drop_last() =~= prior);
        let pp=wire::public_law(ps);
        assert(pp.drop_last() =~= wire::public_law(prior));
        let a=x.trace::<D>();let b=channel::readouts(releases(x.output));
        same_test(x.real.0,a);same_test(x.real.0,b);
        if x.conforms::<D>() {matched_decision(x.real.0,a,b);}
        assert(pp.last()==((x.real.0,a),w));
    }
}
pub open spec fn cuts<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>)->nat {
    wire::counts::<T,D,Config>(channel::samples::<T,D,Config>(sources(xs),schedule(),2),
        policy(),schedule(),observer(),2).cuts
}
pub open spec fn observed<'a,T:Transport>(xs:Law<Pair<'a,T>>)->nat {
    dist::expectation(sources(xs),public::source_test(schedule(),observer(),2))
}
// Each arm supplies a coupling of its reached-source and actual public game
// populations. Different couplings and row counts are permitted in each arm.
pub proof fn application<'a,T:Transport,D:Hash>(left:Law<Pair<'a,T>>,right:Law<Pair<'a,T>>,
    digest:spec_fn(Seq<u8>)->[u8;32],epsilon:nat)
    requires channel::reached::<T,D,Config>(sources(left),schedule(),2,digest),
        channel::reached::<T,D,Config>(sources(right),schedule(),2,digest),
        dist::weight(left)==dist::weight(right),
        ({
            let w=dist::weight(left);
            let normal=wire::guess(pass(left),pass(right),w);
            let complemented=wire::guess(pass(right),pass(left),w);
            normal<=complemented+2*epsilon && complemented<=normal+2*epsilon
        }),
    ensures wire::gap(observed(left),observed(right))<=cuts::<T,D>(left)+cuts::<T,D>(right)
        +mismatches::<T,D>(left)+epsilon+mismatches::<T,D>(right),
{
    count_pairs::<T,D>(left);count_pairs::<T,D>(right);
    channel::application_test_bound::<T,D,Config>(sources(left),sources(right),games(left),games(right),
        policy(),schedule(),observer(),2,digest,epsilon);
}
pub open spec fn in_header(a:Packets,b:Packets,i:nat)->bool {
    a.request is Some && b.request is Some && a.receipt is Some && b.receipt is Some &&
        a.request.unwrap().len()==b.request.unwrap().len() && 4+a.request.unwrap().len()<=i<8+a.request.unwrap().len()
}
pub open spec fn at_header(c:Config,a:wire::Trace,b:wire::Trace,p:Probe,d:bool)->bool {
    let i=p.offset as nat;
    i>=p.limit || i>=if d {c.second_written} else {c.first_written} ||
        in_header(wire::packets(a,p.poll(d).lane),wire::packets(b,p.poll(d).lane),i)
}
// A cross-secret pair with the same public configuration can read distinct
// requests and receipts. If every reached byte is cut or in the receipt length
// header on both sides, the game guessing term is exactly zero.
pub open spec fn headers(c:Config,a:wire::Trace,b:wire::Trace)->bool {
    let next=if decision(c,a,c.first,false) {c.on_hit} else {c.on_miss};
    at_header(c,a,b,c.first,false) && at_header(c,a,b,next,true)
}
pub proof fn header_test(c:Config,a:wire::Trace,b:wire::Trace)
    requires headers(c,a,b), ensures evaluate(c,a)==evaluate(c,b),
{
    assert(match_probe(c,a,b,c.first,false));
    let next=if decision(c,a,c.first,false) {c.on_hit} else {c.on_miss};
    assert(match_probe(c,a,b,next,true));
    matched_decision(c,a,b);
}
pub open spec fn header_pair<'a,T:Transport>(xs:Law<Pair<'a,T>>,ys:Law<Pair<'a,T>>)->bool
    decreases xs.len(),
{
    xs.len()==ys.len() && (xs.len()==0 || ({
        let (x,w)=xs.last();let (y,v)=ys.last();
        &&& w==v
        &&& w>0 ==> x.real.0==y.real.0 && headers(x.real.0,
            channel::readouts(releases(x.output)),channel::readouts(releases(y.output)))
        &&& header_pair(xs.drop_last(),ys.drop_last())
    }))
}
pub proof fn header_counts<'a,T:Transport>(xs:Law<Pair<'a,T>>,ys:Law<Pair<'a,T>>)
    requires header_pair(xs,ys),
    ensures pass(xs)==pass(ys),dist::weight(xs)==dist::weight(ys),
    decreases xs.len(),
{
    if xs.len()>0 {
        header_counts(xs.drop_last(),ys.drop_last());
        let (x,w)=xs.last();let (y,v)=ys.last();
        if w>0 {header_test(x.real.0,channel::readouts(releases(x.output)),channel::readouts(releases(y.output)));}
        assert(games(xs).drop_last() =~= games(xs.drop_last()));
        assert(games(ys).drop_last() =~= games(ys.drop_last()));
    }
}
pub proof fn application_headers<'a,T:Transport,D:Hash>(left:Law<Pair<'a,T>>,right:Law<Pair<'a,T>>,
    digest:spec_fn(Seq<u8>)->[u8;32])
    requires channel::reached::<T,D,Config>(sources(left),schedule(),2,digest),
        channel::reached::<T,D,Config>(sources(right),schedule(),2,digest),header_pair(left,right),
    ensures wire::gap(observed(left),observed(right))<=cuts::<T,D>(left)+cuts::<T,D>(right)
        +mismatches::<T,D>(left)+mismatches::<T,D>(right),
{
    header_counts(left,right);application::<T,D>(left,right,digest,0);
}
}
