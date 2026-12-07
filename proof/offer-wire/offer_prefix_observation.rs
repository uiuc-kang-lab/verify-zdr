// Partial public offers on an ordered, byte-preserving stream.
use vstd::prelude::*;
use confined_boundary::{effects::{self,Io}, offer,stream::{self,Raw}};
verus! {

pub type Bytes=Seq<u8>;
pub open spec fn canonical(o:offer::Offer)->Bytes {
    seq![90u8,84,79,49]+o.key@+o.deployment[0]@+o.deployment[1]@+o.deployment[2]@+o.deployment[3]@
        +offer::word_bytes(o.max_request)+offer::word_bytes(o.max_response)+offer::word_bytes(o.evidence.len() as u32)+o.evidence@
}
proof fn field(b:Bytes,i:int,n:u32)
    requires 0<=i,i+4<=b.len(),offer::word(b,i)==n,
    ensures b.subrange(i,i+4)==offer::word_bytes(n),
{
    let s=b.subrange(i,i+4);
    assert forall|j:int|0<=j<4 implies #[trigger]s[j]==b[i+j] by{}
    assert(s[0]==b[i] && s[1]==b[i+1] && s[2]==b[i+2] && s[3]==b[i+3]);
    offer::canonical_word(s,n);
}
pub proof fn unique_body(b:Bytes,o:offer::Offer)
    requires offer::matches_offer(b,o),ensures b==canonical(o),{
    field(b,164,o.max_request);field(b,168,o.max_response);field(b,172,o.evidence.len() as u32);
    assert(b.subrange(0,4) =~= seq![90u8,84,79,49]);
    assert(b =~= b.subrange(0,4)+b.subrange(4,36)+b.subrange(36,68)+b.subrange(68,100)
        +b.subrange(100,132)+b.subrange(132,164)+b.subrange(164,168)+b.subrange(168,172)
        +b.subrange(172,176)+b.subrange(176,b.len() as int));
}
pub open spec fn expected(key:[u8;32],deployment:[[u8;32];4],doc:&[u8])->Bytes{
    canonical(offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc})
}
pub fn encode(key:[u8;32],deployment:[[u8;32];4],doc:&[u8])->(bytes:Vec<u8>)
    requires 0<doc.len()<=12262,
    ensures bytes@==expected(key,deployment,doc),bytes.len()==176+doc.len(),
        offer::matches_offer(bytes@,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc}),
{
    let mut body=vec![0u8;176+doc.len()];
    let ok=offer::encode(&mut body,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc});
    assert(ok);proof{unique_body(body@,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc});}
    body
}
pub fn sender<I:Io>(io:&mut I,key:[u8;32],deployment:[[u8;32];4],doc:&[u8])->(r:(Vec<u8>,Result<(),effects::Error>))
    requires 0<doc.len()<=12262,
    ensures r.0@==expected(key,deployment,doc),
        offer::matches_offer(r.0@,offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc}),
        effects::extension(old(io).observed(),final(io).observed(),effects::frame(r.0@)),
        r.1 is Ok ==> final(io).observed()==old(io).observed()+effects::frame(r.0@),
        old(io).received()==final(io).received(),
{
    let body=encode(key,deployment,doc);
    let result=effects::write_frame(io,&body,offer::HEADER+offer::MAX_EVIDENCE);(body,result)
}

// Each count belongs to one endpoint and one operation. Relay is an ordered
// public forwarding link; its positive chunks need not respect the sender's or
// receiver's syscall boundaries. Empty progress on a native endpoint is EOF.
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Lane{Send,Relay,Receive}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Act{Move(Lane,usize),Interrupted(Lane),Zero(Lane),Error(Lane),Cancel(Lane),Stop}
pub struct Flow{pub sent:Bytes,pub arrived:Bytes,pub read:Bytes,
    pub send_closed:bool,pub relay_closed:bool,pub read_closed:bool,pub stopped:bool}
pub open spec fn empty()->Flow{Flow{sent:Seq::empty(),arrived:Seq::empty(),read:Seq::empty(),
    send_closed:false,relay_closed:false,read_closed:false,stopped:false}}
pub open spec fn agrees(s:Flow,wire:Bytes)->bool{
    &&& s.sent.len()<=wire.len() && s.sent==wire.take(s.sent.len() as int)
    &&& s.arrived.len()<=s.sent.len() && s.arrived==s.sent.take(s.arrived.len() as int)
    &&& s.read.len()<=s.arrived.len() && s.read==s.arrived.take(s.read.len() as int)
}
pub open spec fn bytes(s:Flow,l:Lane)->Bytes{match l{Lane::Send=>s.sent,Lane::Relay=>s.arrived,Lane::Receive=>s.read}}
pub open spec fn supply(s:Flow,l:Lane,w:Bytes)->Bytes{match l{Lane::Send=>w,Lane::Relay=>s.sent,Lane::Receive=>s.arrived}}
pub open spec fn closed(s:Flow,l:Lane)->bool{match l{Lane::Send=>s.send_closed,Lane::Relay=>s.relay_closed,Lane::Receive=>s.read_closed}}
pub open spec fn span(l:Lane,i:nat,n:nat)->nat{if l!=Lane::Relay && i<4{4}else{n}}
pub open spec fn active(s:Flow,l:Lane,w:Bytes)->bool{!s.stopped && !closed(s,l) && bytes(s,l).len()<w.len()}
pub open spec fn enabled(s:Flow,a:Act,w:Bytes)->bool{
    match a{
        Act::Move(l,k)=>{let i=bytes(s,l).len();active(s,l,w) && k>0 && i+k<=supply(s,l,w).len() && i+k<=span(l,i,w.len())},
        Act::Interrupted(l)|Act::Zero(l)|Act::Error(l)=>active(s,l,w),
        Act::Cancel(l)=>!s.stopped && !closed(s,l),Act::Stop=>!s.stopped,
    }
}
pub open spec fn next(s:Flow,a:Act,w:Bytes)->Flow{
    match a{
        Act::Stop=>Flow{stopped:true,..s},Act::Interrupted(_)=>s,
        Act::Zero(l)|Act::Error(l)|Act::Cancel(l)=>match l{Lane::Send=>Flow{send_closed:true,..s},
            Lane::Relay=>Flow{relay_closed:true,..s},Lane::Receive=>Flow{read_closed:true,..s}},
        Act::Move(l,k)=>{
            let old=bytes(s,l);let i=old.len() as int;
            let new=old+supply(s,l,w).subrange(i,i+k);
            match l{Lane::Send=>Flow{sent:new,..s},Lane::Relay=>Flow{arrived:new,..s},Lane::Receive=>Flow{read:new,..s}}
        }
    }
}
proof fn chain(a:Bytes,b:Bytes,c:Bytes)
    requires a==b.take(a.len() as int),a.len()<=b.len(),b==c.take(b.len() as int),b.len()<=c.len(),
    ensures a==c.take(a.len() as int),{assert(a =~= c.take(a.len() as int));}
pub proof fn phase(s:Flow,l:Lane,k:usize,w:Bytes)
    requires enabled(s,Act::Move(l,k),w),l!=Lane::Relay,bytes(s,l).len()<4,
    ensures k>0,bytes(s,l).len()+k<=4,{}
pub proof fn interrupted(s:Flow,l:Lane,w:Bytes)
    ensures next(s,Act::Interrupted(l),w)==s,
        closed(next(s,Act::Zero(l),w),l),closed(next(s,Act::Error(l),w),l),
        closed(next(s,Act::Cancel(l),w),l),{}
pub proof fn cannot_continue(s:Flow,a:Act,w:Bytes)
    requires s.stopped,ensures !enabled(s,a,w),{match a{_=>{}}}
pub proof fn step(s:Flow,a:Act,w:Bytes)
    requires agrees(s,w),enabled(s,a,w),
    ensures agrees(next(s,a,w),w),{
    if let Act::Move(l,k)=a{
        let old=bytes(s,l);let src=supply(s,l,w);let i=old.len() as int;
        assert(old+src.subrange(i,i+k) =~= src.take(i+k));
        match l{Lane::Send=>{assert(s.arrived =~= next(s,a,w).sent.take(s.arrived.len() as int));},
            Lane::Relay=>{assert(s.read =~= next(s,a,w).arrived.take(s.read.len() as int));},Lane::Receive=>{}}
    }
}
pub open spec fn replay(w:Bytes,ops:Seq<Act>)->Option<Flow> decreases ops.len(){
    if ops.len()==0{Some(empty())}else{match replay(w,ops.drop_last()){
        Some(s)=>if enabled(s,ops.last(),w){Some(next(s,ops.last(),w))}else{None},None=>None}}
}
pub proof fn induction(w:Bytes,ops:Seq<Act>) ensures replay(w,ops) is Some ==> agrees(replay(w,ops).unwrap(),w),decreases ops.len(),{
    if ops.len()>0{induction(w,ops.drop_last());if let Some(s)=replay(w,ops.drop_last()){
        if enabled(s,ops.last(),w){step(s,ops.last(),w);}
    }}else{assert(w.take(0) =~= Seq::<u8>::empty());assert(Seq::<u8>::empty().take(0) =~= Seq::<u8>::empty());assert(agrees(empty(),w));}
}
pub open spec fn doc_count(n:nat)->nat{if n<=180{0}else{(n-180) as nat}}
pub open spec fn document_part(b:Bytes)->Bytes{if b.len()<=180{Seq::empty()}else{b.skip(180)}}
pub proof fn visible(o:offer::Offer,body:Bytes,ops:Seq<Act>,lane:Lane)
    requires offer::matches_offer(body,o),replay(effects::frame(body),ops) is Some,
    ensures ({let w=effects::frame(body);let s=replay(w,ops).unwrap();let b=bytes(s,lane);
        &&& s.read.len()<=s.arrived.len()<=s.sent.len()<=w.len()
        &&& body==canonical(o) && b==w.take(b.len() as int)
        &&& doc_count(b.len())<=o.evidence.len()
        &&& document_part(b)==o.evidence@.take(doc_count(b.len()) as int)
        &&& (forall|j:int|0<=j<doc_count(b.len()) ==> #[trigger]b[180+j]==o.evidence@[j])
        &&& (b.len()==w.len() <==> doc_count(b.len())==o.evidence.len()) }),
{
    let w=effects::frame(body);let s=replay(w,ops).unwrap();induction(w,ops);unique_body(body,o);
    chain(s.arrived,s.sent,w);chain(s.read,s.arrived,w);
    let b=bytes(s,lane);assert(b==w.take(b.len() as int));
    assert(w.skip(180) =~= o.evidence@);
    if b.len()<=180{assert(o.evidence@.take(0) =~= Seq::<u8>::empty());}
    else{assert(b.skip(180) =~= o.evidence@.take(doc_count(b.len()) as int));}
    assert forall|j:int|0<=j<doc_count(b.len()) implies #[trigger]b[180+j]==o.evidence@[j] by{
        assert(w.skip(180)[j]==w[180+j]);}
}
// A positive reported count can be replaced by any smaller *separate* legal
// short transfer. This characterizes observational prefixes; it does not
// claim that an individual native syscall returns twice.
pub proof fn shorten(s:Flow,l:Lane,k:usize,j:usize,w:Bytes)
    requires agrees(s,w),enabled(s,Act::Move(l,k),w),0<j<=k,
    ensures enabled(s,Act::Move(l,j),w),
        bytes(next(s,Act::Move(l,j),w),l)==bytes(next(s,Act::Move(l,k),w),l).take((bytes(s,l).len()+j) as int),
        enabled(next(s,Act::Move(l,j),w),Act::Stop,w),{
    assert(bytes(next(s,Act::Move(l,j),w),l) =~= bytes(next(s,Act::Move(l,k),w),l).take((bytes(s,l).len()+j) as int));
}
// At any cut, matching the count of a real source observation suffices.
// No equality of the underlying byte strings is assumed here.
pub proof fn actual_sent(before:Bytes,after:Bytes,body:Bytes,s:Flow)
    requires effects::extension(before,after,effects::frame(body)),agrees(s,effects::frame(body)),
        s.sent.len()==after.len()-before.len(),
    ensures after==before+s.sent,s.read==effects::frame(body).take(s.read.len() as int),
        s.read==s.sent.take(s.read.len() as int),{
    let n=choose|n:int|0<=n<=effects::frame(body).len() && after==before+effects::frame(body).take(n);
    chain(s.arrived,s.sent,effects::frame(body));chain(s.read,s.arrived,s.sent);chain(s.read,s.sent,effects::frame(body));
}

pub proof fn earlier(w:Bytes,ops:Seq<Act>,k:int)
    requires replay(w,ops) is Some,0<=k<=ops.len(),
    ensures replay(w,ops.take(k)) is Some,agrees(replay(w,ops.take(k)).unwrap(),w),
    decreases ops.len(),
{
    if k<ops.len(){
        assert(replay(w,ops.drop_last()) is Some);
        earlier(w,ops.drop_last(),k);assert(ops.drop_last().take(k) =~= ops.take(k));
    }else{assert(ops.take(k) =~= ops);induction(w,ops);}
}
pub proof fn cancel_now(w:Bytes,ops:Seq<Act>)
    requires replay(w,ops) is Some,!replay(w,ops).unwrap().stopped,
    ensures replay(w,ops.push(Act::Stop))==Some(Flow{stopped:true,..replay(w,ops).unwrap()}),{
    assert(ops.push(Act::Stop).drop_last() =~= ops);assert(ops.push(Act::Stop).last()==Act::Stop);
}

#[derive(Clone,Copy)]
pub enum ReadStep{Positive(usize),Interrupted,Zero,Failed,Cancel}
// An executable lossless client input for a *particular* ordered relay prefix.
// It calls both original exact-read loops, preserving the split at byte four.
pub struct Receiver<'a>{data:&'a[u8],script:&'a[ReadStep],index:usize,pos:usize}
impl<'a> Receiver<'a>{
    pub fn new(data:&'a[u8],script:&'a[ReadStep])->(r:Self)
        ensures r.input()==data@,r.taken().len()==0,r.taken()==Seq::<u8>::empty(),{
        assert(data@.take(0) =~= Seq::<u8>::empty());Receiver{data,script,index:0,pos:0}
    }
    pub closed spec fn input(&self)->Bytes{self.data@}
    pub closed spec fn taken(&self)->Bytes{self.data@.take(if self.pos<=self.data.len(){self.pos as int}else{0int})}
    pub fn count(&self)->(n:usize) ensures n==self.taken().len(),{
        if self.pos<=self.data.len(){self.pos}else{0}
    }
    pub proof fn ordered(&self) ensures self.taken().len()<=self.input().len(),self.taken()==self.input().take(self.taken().len() as int),{}
}
impl<'a> Raw for Receiver<'a>{
    closed spec fn observed(&self)->Bytes{self.input()}
    closed spec fn received(&self)->Bytes{self.taken()}
    fn read_once(&mut self,buf:&mut[u8])->(step:stream::Step)
    {
        if self.index>=self.script.len() || self.pos>self.data.len(){return stream::Step::Failed;}
        let what=self.script[self.index];self.index+=1;
        match what{
            ReadStep::Interrupted=>stream::Step::Interrupted,ReadStep::Zero=>stream::Step::Progress(0),
            ReadStep::Failed|ReadStep::Cancel=>stream::Step::Failed,
            ReadStep::Positive(n)=>{
                if n==0 || n>buf.len() || n>self.data.len()-self.pos{return stream::Step::Failed;}
                let old_pos=self.pos;let end=old_pos+n;
                buf[..n].copy_from_slice(&self.data[old_pos..end]);self.pos=end;
                assert(buf@.take(n as int) =~= self.data@.subrange(old_pos as int,end as int));
                assert(self.data@.take(end as int) =~= self.data@.take(old_pos as int)+buf@.take(n as int));
                stream::Step::Progress(n)
            }
        }
    }
    fn write_once(&mut self,_buf:&[u8])->(step:stream::Step){stream::Step::Failed}
    fn flush_once(&mut self)->(ok:bool){true}
}
// This paired read-only adapter uses the relay's already reached public output
// as the fixed output history, and the client's consumption as the independent
// input history. No method writes any new bytes on either endpoint.
impl<'a> Io for Receiver<'a>{
    open spec fn observed(&self)->Bytes{self.input()}
    open spec fn received(&self)->Bytes{self.taken()}
    fn read_exact(&mut self,buf:&mut[u8])->(ok:bool){stream::read_exact(self,buf)}
    fn write_all(&mut self,_buf:&[u8])->(ok:bool){
        assert(_buf@.take(0) =~= Seq::<u8>::empty());
        assert(self.input()+_buf@.take(0) =~= self.input());
        false
    }
    fn flush(&mut self)->(ok:bool){true}
}
pub fn receive<'a>(arrival:&'a[u8],script:&'a[ReadStep],buffer:&mut[u8])
    ->(out:(Result<usize,effects::Error>,usize))
    ensures final(buffer)@.len()==old(buffer)@.len(),out.1<=arrival.len(),
        effects::frame_read(out.0,arrival@.take(out.1 as int),final(buffer)@,(offer::HEADER+offer::MAX_EVIDENCE) as usize),
{
    let mut r=Receiver::new(arrival,script);
    let result=effects::read_frame(&mut r,buffer,offer::HEADER+offer::MAX_EVIDENCE);
    proof{r.ordered();}
    (result,r.count())
}
pub open spec fn faithful(source:Bytes,captured:Bytes)->bool{
    captured.len()<=source.len() && captured==source.take(captured.len() as int)
}
pub proof fn interpreted(o:offer::Offer,body:Bytes,a:Bytes,count:usize,result:Result<usize,effects::Error>,buffer:Bytes)
    requires offer::matches_offer(body,o),faithful(effects::frame(body),a),count<=a.len(),
        effects::frame_read(result,a.take(count as int),buffer,(offer::HEADER+offer::MAX_EVIDENCE) as usize),
    ensures ({let w=effects::frame(body);let got=a.take(count as int);
        &&& faithful(w,got) && document_part(got)==o.evidence@.take(doc_count(count as nat) as int)
        &&& (result is Ok ==> got==w && count==180+o.evidence.len() && buffer.take(result->Ok_0 as int)==body)
        &&& (count<w.len() ==> !(result is Ok)) }),
{
    let w=effects::frame(body);let got=a.take(count as int);
    assert(got =~= w.take(count as int));assert(w.skip(180) =~= o.evidence@);
    if count<=180{assert(o.evidence@.take(0) =~= Seq::<u8>::empty());}
    else{assert(got.skip(180) =~= o.evidence@.take(doc_count(count as nat) as int));}
    if let Ok(n)=result{
        assert(got.take(4) =~= offer::word_bytes(n as u32));
        assert(w.take(4) =~= offer::word_bytes(body.len() as u32));
        assert(got.take(4) =~= w.take(4));
        assert(offer::word(got,0)==offer::word(w,0));
        assert(n==body.len()) by{
            let l=n as u32;let r=body.len() as u32;
            assert(offer::word_bytes(l)==offer::word_bytes(r));
            assert(((l>>24) as u8)==((r>>24) as u8) && ((l>>16) as u8)==((r>>16) as u8)
                && ((l>>8) as u8)==((r>>8) as u8) && l as u8==r as u8);
            assert(l==r) by(bit_vector) requires ((l>>24) as u8)==((r>>24) as u8) && ((l>>16) as u8)==((r>>16) as u8)
                && ((l>>8) as u8)==((r>>8) as u8) && l as u8==r as u8;
        }
        assert(got =~= w);assert(got.skip(4) =~= body);assert(got.skip(4) =~= buffer.take(n as int));
    }
}
pub proof fn client(o:offer::Offer,body:Bytes,ops:Seq<Act>,count:usize,result:Result<usize,effects::Error>,buffer:Bytes)
    requires offer::matches_offer(body,o),replay(effects::frame(body),ops) is Some,
        ({let arrival=replay(effects::frame(body),ops).unwrap().arrived;
            count<=arrival.len() && effects::frame_read(result,arrival.take(count as int),buffer,(offer::HEADER+offer::MAX_EVIDENCE) as usize)}),
    ensures ({let w=effects::frame(body);let arrival=replay(w,ops).unwrap().arrived;let got=arrival.take(count as int);
        &&& faithful(w,got) && document_part(got)==o.evidence@.take(doc_count(count as nat) as int)
        &&& (result is Ok ==> got==w && count==180+o.evidence.len() && buffer.take(result->Ok_0 as int)==body)
        &&& (count<w.len() ==> !(result is Ok)) }),
{
    visible(o,body,ops,Lane::Relay);
    interpreted(o,body,replay(effects::frame(body),ops).unwrap().arrived,count,result,buffer);
}

pub struct Writer<'a>{script:&'a[ReadStep],index:usize,sent:Vec<u8>}
impl<'a> Raw for Writer<'a>{
    closed spec fn observed(&self)->Bytes{self.sent@}
    closed spec fn received(&self)->Bytes{Seq::empty()}
    fn read_once(&mut self,_buf:&mut[u8])->(step:stream::Step){stream::Step::Failed}
    fn write_once(&mut self,buf:&[u8])->(step:stream::Step){
        if self.index>=self.script.len(){return stream::Step::Failed;}
        let what=self.script[self.index];self.index+=1;
        match what{
            ReadStep::Interrupted=>stream::Step::Interrupted,ReadStep::Zero=>stream::Step::Progress(0),
            ReadStep::Failed|ReadStep::Cancel=>stream::Step::Failed,
            ReadStep::Positive(n)=>{if n==0 || n>buf.len(){return stream::Step::Failed;}
                self.sent.extend_from_slice(&buf[..n]);stream::Step::Progress(n)}
        }
    }
    fn flush_once(&mut self)->(ok:bool){true}
}
impl<'a> Io for Writer<'a>{
    closed spec fn observed(&self)->Bytes{self.sent@}
    closed spec fn received(&self)->Bytes{Seq::empty()}
    fn read_exact(&mut self,buf:&mut[u8])->(ok:bool){stream::read_exact(self,buf)}
    fn write_all(&mut self,buf:&[u8])->(ok:bool){stream::write_all(self,buf)}
    fn flush(&mut self)->(ok:bool){true}
}

pub struct Capture{pub sent:Vec<u8>,pub reached:usize,pub consumed:usize,
    pub write:Result<(),effects::Error>,pub read:Result<usize,effects::Error>}
pub open spec fn read_bytes(c:&Capture)->Bytes{c.sent@.take(c.reached as int).take(c.consumed as int)}
// Run both production frame operations once on the same actual bytes.
// The relay schedule specifies a maximum reach; it can only forward what
// the actual sender has already produced. Result codes belong to each I/O.
pub fn capture(key:[u8;32],deployment:[[u8;32];4],doc:&[u8],writes:&[ReadStep],reach:usize,
    reads:&[ReadStep],buffer:&mut[u8])->(c:Capture)
    requires 0<doc.len()<=12262,
    ensures ({let b=expected(key,deployment,doc);let w=effects::frame(b);
        &&& c.consumed<=c.reached<=c.sent.len()<=w.len()
        &&& c.reached==if reach<=c.sent.len(){reach}else{c.sent.len()}
        &&& faithful(w,c.sent@) && faithful(w,read_bytes(&c))
        &&& (c.write is Ok ==> c.sent@==w)
        &&& (c.read is Ok ==> c.consumed==180+doc.len() && final(buffer)@.take(c.read->Ok_0 as int)==b)
        &&& (c.consumed<w.len() ==> !(c.read is Ok))
        &&& document_part(read_bytes(&c))==doc@.take(doc_count(c.consumed as nat) as int)
        &&& effects::frame_read(c.read,read_bytes(&c),final(buffer)@,(offer::HEADER+offer::MAX_EVIDENCE) as usize) }),
{
    let mut writer=Writer{script:writes,index:0,sent:Vec::new()};
    let (b,write)=sender(&mut writer,key,deployment,doc);
    let end=if reach<=writer.sent.len(){reach}else{writer.sent.len()};
    let arrival=&writer.sent[..end];
    let (read,count)=receive(arrival,reads,buffer);
    proof{
        let o=offer::Offer{key,deployment,max_request:16392,max_response:61440,evidence:doc};
        // The same source encoder constructed this body before the writes.
        unique_body(b@,o);
        let w=effects::frame(b@);
        let n=choose|n:int|0<=n<=w.len() && writer.sent@==Seq::<u8>::empty()+w.take(n);
        assert(writer.sent@ =~= w.take(n));assert(arrival@ =~= w.take(end as int));
        interpreted(o,b@,arrival@,count,read,buffer@);
    }
    Capture{sent:writer.sent,reached:end,consumed:count,write,read}
}
}
