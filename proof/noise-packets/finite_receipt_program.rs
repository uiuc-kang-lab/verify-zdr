//! A finite public packet-observer program with adaptive jumps and lane revisits.
use receipt_observer::{byte_at,select,Released,Selected};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use receipt_observer::{releases,value_at};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,effects::Hash,finite_oracle::{self as dist,Law},offer,
    receipt_attempts::{first,first_bound,origin,stable_origin},receipt_channel_hybrid::{self as wire,Cut,Packets},
    receipt_channel_trace::{self as channel,DriverView},receipt_gate::Leakage,receipt_public_law::{self as public,Real},
    transcript::{self,History,Lane,Poll,Schedule}};

verus! {
#[derive(Clone,Copy)]
pub struct Read {
    pub session:u64,pub reverse:bool,pub limit:u64,pub offset:u64,pub expected:Option<u8>,
    pub first_cut:u64,pub poll_before:usize,pub yes:usize,pub no:usize,
}
impl Read {
    pub open spec fn poll(self)->Poll {Poll{lane:(self.session as nat,self.reverse),limit:self.limit as nat}}
    pub open spec fn jump(self,bytes:Seq<u8>)->usize {
        if (if self.offset<bytes.len() {Some(bytes[self.offset as int])} else {None})==self.expected {self.yes} else {self.no}
    }
}
#[derive(Clone,Copy)]
pub enum Node {Halt(bool),Read(Read)}
pub struct Program<'a>{pub code:&'a [Node],pub start:usize,pub budget:usize,pub fallback:bool}
pub open spec fn node(p:Program,i:usize)->Node {if i<p.code@.len() {p.code@[i as int]} else {Node::Halt(p.fallback)}}
pub open spec fn answer(p:Program,i:usize)->bool {match node(p,i) {Node::Halt(b)=>b,Node::Read(_)=>p.fallback}}
pub open spec fn pc(p:Program,h:History)->usize decreases h.len() {
    if h.len()==0 {p.start} else {
        let prev=pc(p,h.drop_last());
        match node(p,prev) {Node::Halt(_)=>prev,Node::Read(op)=>op.jump(h.last().bytes)}
    }
}
pub open spec fn announced(p:Program,h:History)->nat {
    match node(p,pc(p,h)) {Node::Halt(_)=>0nat,Node::Read(op)=>op.first_cut as nat}
}
pub open spec fn policy<'a>()->Cut<Program<'a>> {
    |p:Program<'a>,h:History,_:Lane,fields:Packets| Leakage{request:fields.request is Some,
        receipt:fields.receipt is Some,written:announced(p,h)}
}
pub open spec fn schedule<'a>()->spec_fn(Program<'a>)->Schedule {
    |p:Program<'a>| |h:History| if h.len()>=p.budget {None} else {
        match node(p,pc(p,h)) {Node::Halt(_)=>None,Node::Read(op)=>if h.len()<op.poll_before {Some(op.poll())} else {None}}
    }
}
pub open spec fn observer<'a>()->spec_fn(Program<'a>,History)->bool {
    |p:Program<'a>,h:History| answer(p,pc(p,h))
}

pub open spec fn extent(pk:Packets,w:nat)->nat {
    if pk.request is None {0} else {
        let receipt=match pk.receipt {None=>0nat,Some(frame)=>4+if frame.len()<4 {0nat}
            else if frame.len()>36 {32nat} else {(frame.len()-4) as nat}};
        let full=4+pk.request.unwrap().len()+receipt;
        if full<w {full} else {w}
    }
}
pub open spec fn delivered(pk:Packets,w:nat,start:nat,limit:nat)->nat {
    let len=extent(pk,w);
    if start>=len {0} else if len-start<limit {(len-start) as nat} else {limit}
}
pub open spec fn probe(pk:Packets,w:nat,start:nat,op:Read)->Option<u8> {
    if op.offset>=delivered(pk,w,start,op.limit as nat) {None}
    else {value_at(pk,w,w,start+op.offset as nat)}
}
// The formula also covers a released receipt shorter than its digest or header.
#[verifier::rlimit(30)]
pub proof fn wire_read(p:Program,trace:wire::Trace,h:History,op:Read)
    ensures ({
        let lane=op.poll().lane;let start=transcript::consumed(h,lane);
        let written=announced(p,origin(h,lane));let pk=wire::packets(trace,lane);
        let bytes=wire::wire_step((p,trace),policy(),h,op.poll()).bytes;
        &&& bytes.len()==delivered(pk,written,start,op.limit as nat)
        &&& probe(pk,written,start,op)==if op.offset<bytes.len() {Some(bytes[op.offset as int])} else {None}
    }),
{
    let lane=op.poll().lane;let start=transcript::consumed(h,lane);
    let written=announced(p,origin(h,lane));let pk=wire::packets(trace,lane);
    let input=wire::announced((p,trace),policy(),h,lane);
    let raw=pk.request.unwrap_or(Seq::empty());
    let req=confined_boundary::receipt_gate::request_prefix(input.leak,raw);
    let d=confined_boundary::receipt_demand::demand(input,start,op.limit as nat);
    let suffix=if d.hashes() {wire::fragment(pk.receipt,d.lo,d.hi)} else {Seq::empty()};
    let bytes=d.request+d.header+suffix;
    let i=op.offset as int;let pos=start+i;
    assert(offer::word_bytes(raw.len() as u32).len()==4 && offer::word_bytes(32).len()==4);
    assert(d.request.len()<=op.limit);
    if d.header.len()>0 {assert(req.len()==4+raw.len() && pk.receipt is Some);}
    if d.hashes() {assert(req.len()==4+raw.len() && pk.receipt is Some);}
    assert(bytes.len()==delivered(pk,written,start,op.limit as nat));
    if i<d.request.len() {
        assert(d.request[i]==req[pos]);
        if pos<4 {assert(req[pos]==offer::word_bytes(raw.len() as u32)[pos]);}
        else {assert(req[pos]==raw[pos-4]);}
    } else if i<d.request.len()+d.header.len() {
        assert(d.header[i-d.request.len()]==offer::word_bytes(32)[pos-4-raw.len()]);
    } else if i<bytes.len() {
        assert(pk.receipt is Some && suffix[i-d.request.len()-d.header.len()]==pk.receipt.unwrap()[pos-4-raw.len()]);
    }
}

pub fn available(fields:&Selected,w:u64)->(n:u64)
    ensures n as nat==extent(fields.model(),w as nat),
{
    let raw=match fields.raw {Some(b)=>b,None=>return 0};
    let receipt:u128=match fields.frame {None=>0,Some(b)=>{
        let n=b.len();4+if n<4 {0} else if n>36 {32} else {(n-4) as u128}
    }};
    let full=4+raw.len() as u128+receipt;
    if full<w as u128 {full as u64} else {w}
}
pub fn read(fields:&Selected,w:u64,start:u64,op:&Read)->(result:(u64,Option<u8>))
    ensures result.0 as nat==delivered(fields.model(),w as nat,start as nat,op.limit as nat),
        result.1==probe(fields.model(),w as nat,start as nat,*op),start+result.0<=u64::MAX,
{
    let len=available(fields,w);
    let remaining=if start>=len {0} else {len-start};
    let n=if remaining<op.limit {remaining} else {op.limit};
    let byte=if op.offset>=n {None} else {byte_at(fields,w,w,start+op.offset)};
    (n,byte)
}
#[derive(Clone,Copy,Default)]
pub struct Entry {pub session:u64,pub reverse:bool,pub cursor:u64,pub written:u64}
impl Entry {
    pub open spec fn lane(self)->Lane {(self.session as nat,self.reverse)}
}
pub open spec fn latest(s:Seq<Entry>,l:Lane)->Option<(u64,u64)> decreases s.len() {
    if s.len()==0 {None} else if s.last().lane()==l {Some((s.last().cursor,s.last().written))}
    else {latest(s.drop_last(),l)}
}

pub fn lookup(s:&[Entry],used:usize,op:&Read)->(v:Option<(u64,u64)>)
    requires used<=s.len(),
    ensures v==latest(s@.take(used as int),op.poll().lane),
{
    let mut i=0usize;
    let mut result=None;
    while i<used
        invariant i<=used<=s.len(),result==latest(s@.take(i as int),op.poll().lane),
        decreases used-i,
    {
        if s[i].session==op.session && s[i].reverse==op.reverse {result=Some((s[i].cursor,s[i].written));}
        assert(s@.take(i+1).drop_last() =~= s@.take(i as int));
        i+=1;
    }
    result
}

pub open spec fn accurate(p:Program,h:History,s:Seq<Entry>,l:Lane)->bool {
    match latest(s,l) {
        None=>first(h,l)==h.len() && transcript::consumed(h,l)==0,
        Some((cur,cut))=>first(h,l)<h.len() && cur==transcript::consumed(h,l) && cut==announced(p,origin(h,l)),
    }
}
pub proof fn append_entry(p:Program,h:History,s:Seq<Entry>,entry:Entry,out:transcript::Output,l:Lane)
    requires accurate(p,h,s,l),entry.lane()==out.poll.lane,
        entry.cursor==transcript::consumed(h,entry.lane())+out.bytes.len(),
        entry.written==announced(p,origin(h,entry.lane())),
    ensures accurate(p,h.push(out),s.push(entry),l),
{
    first_bound(h,l);
    assert(h.push(out).drop_last() =~= h && s.push(entry).drop_last() =~= s);
    if first(h,l)<h.len() || out.poll.lane==l {stable_origin(h,out,l);}
    assert(transcript::consumed(h.push(out),l)==transcript::consumed(h,l)+
        (if out.poll.lane==l {out.bytes.len()} else {0nat}));
}

pub open spec fn logged(p:Program,h:History,s:Seq<Entry>)->bool {
    forall|i:int| 0<=i<h.len() ==> ({
        let lane=h[i].poll.lane;
        &&& (#[trigger] s[i]).lane()==lane
        &&& s[i].cursor==transcript::consumed(h.take(i+1),lane)
        &&& s[i].written==announced(p,origin(h.take(i),lane))
    })
}
pub proof fn extend_log(p:Program,h:History,s:Seq<Entry>,out:transcript::Output,e:Entry)
    requires h.len()==s.len(),logged(p,h,s),e.lane()==out.poll.lane,
        e.cursor==transcript::consumed(h,e.lane())+out.bytes.len(),
        e.written==announced(p,origin(h,e.lane())),
    ensures logged(p,h.push(out),s.push(e)),
{
    let hx=h.push(out);let next=s.push(e);
    assert(hx.drop_last() =~= h);
    assert forall|i:int| 0<=i<hx.len() implies ({
        let l=hx[i].poll.lane;
        &&& (#[trigger] next[i]).lane()==l && next[i].cursor==transcript::consumed(hx.take(i+1),l)
        &&& next[i].written==announced(p,origin(hx.take(i),l))
    }) by {
        if i<h.len() {
            assert(hx.take(i+1) =~= h.take(i+1) && hx.take(i) =~= h.take(i));
            assert(s[i].lane()==h[i].poll.lane);
        } else {
            assert(hx.take(i+1) =~= hx && hx.take(i) =~= h);
        }
    }
}
// The caller provides one fixed-size scratch entry per permitted poll. Only
// metadata is stored; all payload values are borrowed directly from releases.
pub fn guess(outputs:&[Released],p:&Program,maximum:usize,s:&mut [Entry],complement:bool)->(result:bool)
    requires old(s).len()>=if maximum<p.budget {maximum} else {p.budget},
    ensures result==(complement!=channel::driver_test(policy(),schedule(),observer(),maximum as nat)
        ((*p,releases(outputs@)))),
        ({
            let h=wire::replay((*p,channel::readouts(releases(outputs@))),policy(),schedule()(*p),
                Seq::empty(),maximum as nat);
            &&& h.len()<=maximum && h.len()<=p.budget && h.len()<=final(s)@.len()
            &&& logged(*p,h,final(s)@.take(h.len() as int))
            &&& final(s)@.skip(h.len() as int)==old(s)@.skip(h.len() as int)
        }),
{
    let ghost net=(*p,channel::readouts(releases(outputs@)));
    let ghost mut h:History=Seq::empty();
    let ghost complete=wire::replay(net,policy(),schedule()(*p),h,maximum as nat);
    let mut index=p.start;
    let mut used=0usize;
    while used<maximum && used<p.budget
        invariant used<=maximum,used<=p.budget,s.len()>=if maximum<p.budget {maximum} else {p.budget},
            h.len()==used,index==pc(*p,h),s@.len()==old(s)@.len(),
            logged(*p,h,s@.take(used as int)),
            s@.skip(used as int)==old(s)@.skip(used as int),
            complete==wire::replay(net,policy(),schedule()(*p),Seq::empty(),maximum as nat),
            forall|l:Lane| #[trigger] accurate(*p,h,s@.take(used as int),l),
            complete==wire::replay(net,policy(),schedule()(*p),h,(maximum-used) as nat),
            answer(*p,pc(*p,complete))==channel::driver_test(policy(),schedule(),observer(),maximum as nat)((*p,releases(outputs@))),
            net==(*p,channel::readouts(releases(outputs@))),
        decreases maximum-used,
    {
        if index>=p.code.len() {assert(schedule()(*p)(h) is None);assert(complete==h);return complement!=p.fallback;}
        let op=match p.code[index] {Node::Halt(b)=>{assert(schedule()(*p)(h) is None);assert(complete==h);return complement!=b;},Node::Read(op)=>op};
        if used>=op.poll_before {assert(schedule()(*p)(h) is None);assert(complete==h);return complement!=p.fallback;}
        let ghost lane=op.poll().lane;
        let ls=lookup(s,used,&op);
        assert(accurate(*p,h,s@.take(used as int),lane));
        let (cursor,written)=match ls {
            Some(pair)=>pair,
            None=>{
                assert(h.take(first(h,lane) as int) =~= h);
                (0u64,op.first_cut)
            }
        };
        let fields=select(outputs,op.session,op.reverse);
        let (count,value)=read(&fields,written,cursor,&op);
        let ghost out=wire::wire_step(net,policy(),h,op.poll());
        proof {wire_read(*p,net.1,h,op);}
        assert(count==out.bytes.len());
        let entry=Entry{session:op.session,reverse:op.reverse,cursor:cursor+count,written};
        let ghost prev=s@.take(used as int);
        let ghost prior=s@;
        s[used]=entry;
        assert(s@.take(used+1) =~= prev.push(entry));
        assert(s@.skip(used+1) =~= prior.skip(used as int).skip(1));
        assert(old(s)@.skip(used+1) =~= old(s)@.skip(used as int).skip(1));
        proof {extend_log(*p,h,prev,out,entry);}
        assert forall|l:Lane| #[trigger] accurate(*p,h.push(out),s@.take(used+1),l) by {
            append_entry(*p,h,prev,entry,out,l);
        }
        index=if value==op.expected {op.yes} else {op.no};
        assert(h.push(out).drop_last() =~= h);
        proof {h=h.push(out);}
        used+=1;
    }
    assert(complete==h);
    if index>=p.code.len() {complement!=p.fallback}
    else {match p.code[index] {Node::Halt(b)=>complement!=b,Node::Read(_)=>complement!=p.fallback}}
}
// Reached PCs, cursors and first-poll write policies must stay in step.
// Bytes from old polls outside the program's predicate can differ freely.
pub open spec fn synchronized(p:Program,h:History,k:History)->bool {
    &&& h.len()==k.len() && pc(p,h)==pc(p,k)
    &&& forall|l:Lane| #[trigger] transcript::consumed(h,l)==transcript::consumed(k,l) &&
        first(h,l)==first(k,l) && announced(p,origin(h,l))==announced(p,origin(k,l))
}
pub proof fn append_state(p:Program,h:History,k:History,x:transcript::Output,y:transcript::Output)
    requires synchronized(p,h,k),x.poll==y.poll,x.bytes.len()==y.bytes.len(),
        pc(p,h.push(x))==pc(p,k.push(y)),
    ensures synchronized(p,h.push(x),k.push(y)),
{
    let hx=h.push(x);let ky=k.push(y);
    assert(hx.drop_last() =~= h && ky.drop_last() =~= k);
    assert forall|l:Lane| #[trigger] transcript::consumed(hx,l)==transcript::consumed(ky,l) &&
        first(hx,l)==first(ky,l) && announced(p,origin(hx,l))==announced(p,origin(ky,l)) by {
        first_bound(h,l);first_bound(k,l);
        assert(transcript::consumed(h,l)==transcript::consumed(k,l));
        if first(h,l)<h.len() || x.poll.lane==l {stable_origin(h,x,l);stable_origin(k,y,l);}
        else {
            assert(first(hx,l)==hx.len() && origin(hx,l) =~= hx);
            assert(first(ky,l)==ky.len() && origin(ky,l) =~= ky);
        }
    }
}

pub open spec fn sufficient(a:Packets,b:Packets,w:nat,start:nat,op:Read,headers:bool)->bool {
    let n=delivered(a,w,start,op.limit as nat);let i=start+op.offset as nat;
    &&& n==delivered(b,w,start,op.limit as nat)
    &&& op.offset<n ==> if headers {receipt_observer::in_header(a,b,i)}
        else {receipt_observer::agrees(a,b,w,w,i)}
}
pub proof fn same_probe(a:Packets,b:Packets,w:nat,start:nat,op:Read,headers:bool)
    requires sufficient(a,b,w,start,op,headers),
    ensures probe(a,w,start,op)==probe(b,w,start,op),
{
    if op.offset<delivered(a,w,start,op.limit as nat) {
        let i=start+op.offset as nat;
        assert(receipt_observer::agrees(a,b,w,w,i));
        receipt_observer::matched_value(a,b,w,w,i);
    }
}
pub open spec fn matched(p:Program,a:wire::Trace,b:wire::Trace,h:History,n:nat,headers:bool)->bool
    decreases n,
{
    if n==0 || h.len()>=p.budget {true} else {match node(p,pc(p,h)) {
        Node::Halt(_)=>true,
        Node::Read(op)=>if h.len()>=op.poll_before {true} else {
            let lane=op.poll().lane;
            let start=transcript::consumed(h,lane);let written=announced(p,origin(h,lane));
            sufficient(wire::packets(a,lane),wire::packets(b,lane),written,start,op,headers) &&
                matched(p,a,b,h.push(wire::wire_step((p,a),policy(),h,op.poll())),(n-1) as nat,headers)
        }
    }}
}
pub proof fn paired_replay(p:Program,a:wire::Trace,b:wire::Trace,h:History,k:History,n:nat,headers:bool)
    requires synchronized(p,h,k),matched(p,a,b,h,n,headers),
    ensures ({
        let ha=wire::replay((p,a),policy(),schedule()(p),h,n);
        let hb=wire::replay((p,b),policy(),schedule()(p),k,n);
        pc(p,ha)==pc(p,hb)
    }),
    decreases n,
{
    if n>0 && h.len()<p.budget {
        if let Node::Read(op)=node(p,pc(p,h)) {if h.len()<op.poll_before {
            let lane=op.poll().lane;let start=transcript::consumed(h,lane);let written=announced(p,origin(h,lane));
            let x=wire::wire_step((p,a),policy(),h,op.poll());let y=wire::wire_step((p,b),policy(),k,op.poll());
            assert(transcript::consumed(k,lane)==start);
            same_probe(wire::packets(a,lane),wire::packets(b,lane),written,start,op,headers);
            wire_read(p,a,h,op);wire_read(p,b,k,op);
            assert(x.bytes.len()==y.bytes.len() && op.jump(x.bytes)==op.jump(y.bytes));
            assert(h.push(x).drop_last() =~= h && k.push(y).drop_last() =~= k);
            assert(pc(p,h.push(x))==pc(p,k.push(y)));
            append_state(p,h,k,x,y);
            paired_replay(p,a,b,h.push(x),k.push(y),(n-1) as nat,headers);
        }}
    }
}
pub proof fn same_test(p:Program,a:wire::Trace,b:wire::Trace,n:nat,headers:bool)
    requires matched(p,a,b,Seq::empty(),n,headers),
    ensures wire::public_test(policy(),schedule(),observer(),n)((p,a))==
        wire::public_test(policy(),schedule(),observer(),n)((p,b)),
{
    paired_replay(p,a,b,Seq::empty(),Seq::empty(),n,headers);
}
// One weighted coupling per challenge-bit arm. Its game projection contains
// only the public bytecode/parameters and the driver's labeled released fields.
pub struct Pair<'a,T:Transport> {
    pub real:Real<T,Program<'a>>,pub output:Seq<Released<'a>>,
}
impl<'a,T:Transport> Pair<'a,T> {
    pub open spec fn game(self)->DriverView<Program<'a>> {(self.real.0,releases(self.output))}
    pub open spec fn trace<D:Hash>(self,n:nat)->wire::Trace {
        let h=transcript::run(confined_boundary::receipt_experiment::real_stream(self.real.1),
            schedule()(self.real.0),Seq::empty(),n);
        channel::collected::<T,D>(self.real.1,h)
    }
    pub open spec fn conforms<D:Hash>(self,n:nat)->bool {
        matched(self.real.0,self.trace::<D>(n),channel::readouts(releases(self.output)),Seq::empty(),n,false)
    }
}
pub open spec fn sources<'a,T:Transport>(xs:Law<Pair<'a,T>>)->Law<Real<T,Program<'a>>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {sources(xs.drop_last()).push((xs.last().0.real,xs.last().1))}
}
pub open spec fn games<'a,T:Transport>(xs:Law<Pair<'a,T>>)->Law<DriverView<Program<'a>>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {games(xs.drop_last()).push((xs.last().0.game(),xs.last().1))}
}
pub open spec fn mismatches<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>,n:nat)->nat {
    dist::expectation(xs,|x:Pair<'a,T>| if x.conforms::<D>(n) {0nat} else {1nat})
}
pub open spec fn pass<'a,T:Transport>(xs:Law<Pair<'a,T>>,n:nat)->nat {
    wire::wins(games(xs),channel::driver_test(policy(),schedule(),observer(),n))
}
pub open spec fn packet_count<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>,n:nat)->nat {
    let s=channel::samples::<T,D,Program>(sources(xs),schedule(),n);
    wire::wins(wire::public_law(s),wire::public_test(policy(),schedule(),observer(),n))
}
pub proof fn count_pairs<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>,n:nat)
    ensures dist::weight(sources(xs))==dist::weight(xs),dist::weight(games(xs))==dist::weight(xs),
        wire::gap(packet_count::<T,D>(xs,n),pass(xs,n))<=mismatches::<T,D>(xs,n),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();let (x,w)=xs.last();
        count_pairs::<T,D>(prev,n);
        assert(sources(xs).drop_last() =~= sources(prev));
        assert(games(xs).drop_last() =~= games(prev));
        let ps=channel::samples::<T,D,Program>(sources(xs),schedule(),n);
        let prior=channel::samples::<T,D,Program>(sources(prev),schedule(),n);
        assert(ps.drop_last() =~= prior);
        let pp=wire::public_law(ps);
        assert(pp.drop_last() =~= wire::public_law(prior));
        let a=x.trace::<D>(n);let b=channel::readouts(releases(x.output));
        if x.conforms::<D>(n) {same_test(x.real.0,a,b,n,false);}
        assert(pp.last()==((x.real.0,a),w));
    }
}
pub open spec fn cuts<'a,T:Transport,D:Hash>(xs:Law<Pair<'a,T>>,n:nat)->nat {
    wire::counts::<T,D,Program>(channel::samples::<T,D,Program>(sources(xs),schedule(),n),
        policy(),schedule(),observer(),n).cuts
}
pub open spec fn observed<'a,T:Transport>(xs:Law<Pair<'a,T>>,n:nat)->nat {
    dist::expectation(sources(xs),public::source_test(schedule(),observer(),n))
}
pub proof fn application<'a,T:Transport,D:Hash>(left:Law<Pair<'a,T>>,right:Law<Pair<'a,T>>,
    maximum:usize,digest:spec_fn(Seq<u8>)->[u8;32],eps:nat)
    requires channel::reached::<T,D,Program>(sources(left),schedule(),maximum as nat,digest),
        channel::reached::<T,D,Program>(sources(right),schedule(),maximum as nat,digest),
        dist::weight(left)==dist::weight(right),
        ({
            let n=maximum as nat;let w=dist::weight(left);
            let normal=wire::guess(pass(left,n),pass(right,n),w);
            let comp=wire::guess(pass(right,n),pass(left,n),w);
            normal<=comp+2*eps && comp<=normal+2*eps
        }),
    ensures ({
        let n=maximum as nat;
        wire::gap(observed(left,n),observed(right,n))<=cuts::<T,D>(left,n)+cuts::<T,D>(right,n)
            +mismatches::<T,D>(left,n)+eps+mismatches::<T,D>(right,n)
    }),
{
    let n=maximum as nat;
    count_pairs::<T,D>(left,n);count_pairs::<T,D>(right,n);
    channel::application_test_bound::<T,D,Program>(sources(left),sources(right),games(left),games(right),
        policy(),schedule(),observer(),n,digest,eps);
}

pub open spec fn headers<'a,T:Transport>(xs:Law<Pair<'a,T>>,ys:Law<Pair<'a,T>>,n:nat)->bool
    decreases xs.len(),
{
    xs.len()==ys.len() && (xs.len()==0 || ({
        let (x,w)=xs.last();let (y,v)=ys.last();
        &&& w==v
        &&& w>0 ==> x.real.0==y.real.0 && matched(x.real.0,
            channel::readouts(releases(x.output)),channel::readouts(releases(y.output)),Seq::empty(),n,true)
        &&& headers(xs.drop_last(),ys.drop_last(),n)
    }))
}
pub proof fn header_counts<'a,T:Transport>(xs:Law<Pair<'a,T>>,ys:Law<Pair<'a,T>>,n:nat)
    requires headers(xs,ys,n),
    ensures pass(xs,n)==pass(ys,n),dist::weight(xs)==dist::weight(ys),
    decreases xs.len(),
{
    if xs.len()>0 {
        header_counts(xs.drop_last(),ys.drop_last(),n);
        let (x,w)=xs.last();let (y,v)=ys.last();
        if w>0 {same_test(x.real.0,channel::readouts(releases(x.output)),channel::readouts(releases(y.output)),n,true);}
        assert(games(xs).drop_last() =~= games(xs.drop_last()));
        assert(games(ys).drop_last() =~= games(ys.drop_last()));
    }
}
pub proof fn application_headers<'a,T:Transport,D:Hash>(left:Law<Pair<'a,T>>,right:Law<Pair<'a,T>>,
    maximum:usize,digest:spec_fn(Seq<u8>)->[u8;32])
    requires channel::reached::<T,D,Program>(sources(left),schedule(),maximum as nat,digest),
        channel::reached::<T,D,Program>(sources(right),schedule(),maximum as nat,digest),headers(left,right,maximum as nat),
    ensures ({
        let n=maximum as nat;
        wire::gap(observed(left,n),observed(right,n))<=cuts::<T,D>(left,n)+cuts::<T,D>(right,n)
            +mismatches::<T,D>(left,n)+mismatches::<T,D>(right,n)
    }),
{
    let n=maximum as nat;header_counts(left,right,n);application::<T,D>(left,right,maximum,digest,0);
}
}
