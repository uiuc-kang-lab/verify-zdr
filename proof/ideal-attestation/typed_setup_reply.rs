// Ordinary outputs of a typed public game, relative to their addressed invocation.
pub mod typed_setup_reply {
use super::*;
use confined_boundary::{offer,packet_game};
use packet_environment::{self as pe,PacketPort,Wire,arguments::Arguments};
use packet_reduction::Seed;
use public_context::{self as pc,Published,Offered};
use query_driver::{Call,Address,Input};
verus! {

pub open spec fn first_size(w:Bytes)->int {
    4 + offer::word(w,0)
}
pub open spec fn complete_frame(w:Bytes)->bool {
    w.len()>=4 && first_size(w)==w.len()
}
pub open spec fn pair(w:Bytes)->Option<(Bytes,Bytes)>{
    let n=first_size(w);
    if w.len()>=4 && 4<=n<=w.len() && complete_frame(w.skip(n)) {
        Some((w.take(n),w.skip(n)))
    }else{None}
}

pub proof fn source_frame(body:Bytes)
    requires body.len()<=u32::MAX,
    ensures complete_frame(packet_game::packet_frame(body)),
        packet_game::packet_frame(body).skip(4)==body,
{
    let n=body.len() as u32;
    assert(((n>>24) as u8) as u32*16777216u32+((n>>16) as u8) as u32*65536u32+
        ((n>>8) as u8) as u32*256u32+(n as u8) as u32==n) by(bit_vector);
    let h=offer::word_bytes(n);
    assert(offer::word(h,0)==n);
    assert((h+body).skip(4) =~= body);
}

pub proof fn two_frames(a:Bytes,b:Bytes)
    requires complete_frame(a),complete_frame(b),
    ensures pair(a+b)==Some((a,b)),
{
    assert(first_size(a+b)==first_size(a));
    assert((a+b).take(a.len() as int) =~= a);
    assert((a+b).skip(a.len() as int) =~= b);
}

// Return the split point in the *original* public byte buffer.
// Both four-byte headers and both complete payloads must consume it exactly.
pub fn split(bytes:&[u8])->(out:Option<usize>)
    ensures match out {
        Some(i)=>4<=i<=bytes.len() && pair(bytes@)==Some((bytes@.take(i as int),bytes@.skip(i as int)))
            && complete_frame(bytes@.take(i as int)) && complete_frame(bytes@.skip(i as int)),
        None=>pair(bytes@).is_none()
    },
{
    if bytes.len()<4{return None;}
    let left=offer::read_word(bytes,0) as usize;
    if left>bytes.len()-4{return None;}
    let i=4+left;
    if bytes.len()-i<4{return None;}
    let right=offer::read_word(bytes,i) as usize;
    assert(offer::word(bytes@.skip(i as int),0)==offer::word(bytes@,i as int));
    if right!=bytes.len()-i-4{return None;}
    assert(offer::word(bytes@.take(i as int),0)==offer::word(bytes@,0));
    Some(i)
}

// Once CV atoms have their public byte interpretation, every traffic tuple
// carries all of its ordered fields. Different sum constructors use a public
// constructor field or distinct arity. In particular a projected wire alone
// cannot stand for a tuple containing a counter, group element or status.
pub enum Output { Start(Bytes),Context(Bytes),Ready(Bytes,Bytes),Traffic(Seq<Bytes>) }
// The public traffic constructors of the selected process after its atoms have
// been interpreted as byte strings. Ok and Leak have distinct constructor fields.
pub enum StatusFields { Ok, Leak(Bytes,Bytes) }
pub enum TrafficFields {
    InitiatorFirst(Bytes,Bytes,Bytes), InitiatorFinish(StatusFields),
    ResponderFlight(Bytes,Bytes,StatusFields,Bytes),
    InitiatorSend(Bytes,Bytes,Bytes),ResponderSend(Bytes,Bytes,Bytes),InitiatorReceipt(Bytes),
}
impl StatusFields {
    pub open spec fn fields(self)->Seq<Bytes>{
        match self{Self::Ok=>seq![seq![0u8]],Self::Leak(x,y)=>seq![seq![1u8],x,y]}
    }
}
impl TrafficFields {
    pub open spec fn channel(self)->Input {
        match self{Self::InitiatorFirst(..)=>Input::InitiatorFirst,Self::InitiatorFinish(..)=>Input::InitiatorFinish,
            Self::ResponderFlight(..)=>Input::ResponderFlight,Self::InitiatorSend(..)=>Input::InitiatorSend,
            Self::ResponderSend(..)=>Input::ResponderSend,Self::InitiatorReceipt(..)=>Input::InitiatorReceive}
    }
    pub open spec fn fields(self)->Seq<Bytes>{
        match self{
            Self::InitiatorFirst(g,tag,frame)|Self::InitiatorSend(g,tag,frame)|Self::ResponderSend(g,tag,frame)=>seq![g,tag,frame],
            Self::ResponderFlight(g,tag,s,frame)=>seq![g,tag]+s.fields()+seq![frame],
            Self::InitiatorFinish(s)=>s.fields(),Self::InitiatorReceipt(frame)=>seq![frame]
        }
    }
}
pub open spec fn traffic_read(ch:Input,x:Seq<Bytes>)->Option<TrafficFields>{
    match ch{
        Input::InitiatorFirst if x.len()==3=>Some(TrafficFields::InitiatorFirst(x[0],x[1],x[2])),
        Input::InitiatorFinish if x.len()==1 && x[0]==seq![0u8]=>Some(TrafficFields::InitiatorFinish(StatusFields::Ok)),
        Input::InitiatorFinish if x.len()==3 && x[0]==seq![1u8]=>Some(TrafficFields::InitiatorFinish(StatusFields::Leak(x[1],x[2]))),
        Input::ResponderFlight if x.len()==4 && x[2]==seq![0u8]=>Some(TrafficFields::ResponderFlight(x[0],x[1],StatusFields::Ok,x[3])),
        Input::ResponderFlight if x.len()==6 && x[2]==seq![1u8]=>Some(TrafficFields::ResponderFlight(x[0],x[1],StatusFields::Leak(x[3],x[4]),x[5])),
        Input::InitiatorSend if x.len()==3=>Some(TrafficFields::InitiatorSend(x[0],x[1],x[2])),
        Input::ResponderSend if x.len()==3=>Some(TrafficFields::ResponderSend(x[0],x[1],x[2])),
        Input::InitiatorReceive if x.len()==1=>Some(TrafficFields::InitiatorReceipt(x[0])),
        _=>None,
    }
}
pub proof fn traffic_roundtrip(a:TrafficFields)
    ensures traffic_read(a.channel(),a.fields())==Some(a),
{
    match a{
        TrafficFields::ResponderFlight(_,_,s,_)|TrafficFields::InitiatorFinish(s)=>{
            match s{StatusFields::Ok=>{},StatusFields::Leak(_,_)=>{}}
        },_=>{}
    }
}
pub proof fn traffic_injective(a:TrafficFields,b:TrafficFields)
    requires a.channel()==b.channel(),a.fields()==b.fields(),
    ensures a==b,
{traffic_roundtrip(a);traffic_roundtrip(b);}

pub enum Reply {
    Start(Vec<u8>),Context(Vec<u8>),Ready(Vec<u8>,Vec<u8>),Traffic(Vec<Vec<u8>>),
}
impl Reply {
    pub open spec fn public(&self)->Output {
        match self {
            Self::Start(x)=>Output::Start(x@),Self::Context(x)=>Output::Context(x@),
            Self::Ready(a,b)=>Output::Ready(a@,b@),
            Self::Traffic(xs)=>Output::Traffic(xs@.map(|_:int,v:Vec<u8>|v@)),
        }
    }
}
// A challenger returns the public process constructor, including each
// individual traffic field. Only the decoder uses a generic traffic field list.
pub enum TrafficStatus { Ok, Leak(Vec<u8>,Vec<u8>) }
impl TrafficStatus {
    pub open spec fn value(&self)->StatusFields{
        match self{Self::Ok=>StatusFields::Ok,Self::Leak(x,y)=>StatusFields::Leak(x@,y@)}
    }
    fn append(self,xs:&mut Vec<Vec<u8>>)
        ensures final(xs)@.map(|_:int,v:Vec<u8>|v@)==old(xs)@.map(|_:int,v:Vec<u8>|v@)+self.value().fields(),
    {
        let ghost before=xs@.map(|_:int,v:Vec<u8>|v@);
        match self{
            Self::Ok=>{let mut tag=Vec::new();tag.push(0);xs.push(tag);},
            Self::Leak(x,y)=>{let mut tag=Vec::new();tag.push(1);xs.push(tag);xs.push(x);xs.push(y);}
        }
        assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= before+self.value().fields());
    }
}
pub enum TrafficReply{
    InitiatorFirst(Vec<u8>,Vec<u8>,Vec<u8>),InitiatorFinish(TrafficStatus),
    ResponderFlight(Vec<u8>,Vec<u8>,TrafficStatus,Vec<u8>),InitiatorSend(Vec<u8>,Vec<u8>,Vec<u8>),
    ResponderSend(Vec<u8>,Vec<u8>,Vec<u8>),InitiatorReceipt(Vec<u8>),
}
impl TrafficReply{
    pub open spec fn value(&self)->TrafficFields{
        match self{
            Self::InitiatorFirst(g,t,w)=>TrafficFields::InitiatorFirst(g@,t@,w@),
            Self::InitiatorFinish(s)=>TrafficFields::InitiatorFinish(s.value()),
            Self::ResponderFlight(g,t,s,w)=>TrafficFields::ResponderFlight(g@,t@,s.value(),w@),
            Self::InitiatorSend(c,t,w)=>TrafficFields::InitiatorSend(c@,t@,w@),
            Self::ResponderSend(c,t,w)=>TrafficFields::ResponderSend(c@,t@,w@),
            Self::InitiatorReceipt(w)=>TrafficFields::InitiatorReceipt(w@),
        }
    }
    pub fn into_fields(self)->(out:Vec<Vec<u8>>)
        ensures out@.map(|_:int,v:Vec<u8>|v@)==self.value().fields(),
    {
        let mut xs=Vec::new();
        match self{
            Self::InitiatorFirst(g,t,w)|Self::InitiatorSend(g,t,w)|Self::ResponderSend(g,t,w)=>{
                xs.push(g);xs.push(t);xs.push(w);
                assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= seq![g@,t@,w@]);
            }
            Self::InitiatorFinish(s)=>{
                s.append(&mut xs);
                assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= s.value().fields());
            }
            Self::ResponderFlight(g,t,s,w)=>{
                xs.push(g);xs.push(t);
                assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= seq![g@,t@]);
                s.append(&mut xs);
                let ghost prefix=xs@.map(|_:int,v:Vec<u8>|v@);
                assert(prefix==seq![g@,t@]+s.value().fields());
                xs.push(w);
                assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= prefix+seq![w@]);
            }
            Self::InitiatorReceipt(w)=>{
                xs.push(w);assert(xs@.map(|_:int,v:Vec<u8>|v@) =~= seq![w@]);
            }
        }
        xs
    }
}
pub enum GameReply {Start(Vec<u8>),Context(Vec<u8>),Ready(Vec<u8>,Vec<u8>),Traffic(TrafficReply)}
impl GameReply{
    pub open spec fn public(&self)->Output{
        match self{
            Self::Start(b)=>Output::Start(b@),Self::Context(b)=>Output::Context(b@),Self::Ready(a,b)=>Output::Ready(a@,b@),
            Self::Traffic(t)=>Output::Traffic(t.value().fields()),
        }
    }
    pub open spec fn channel(&self)->Input{
        match self{Self::Start(_)=>Input::Start,Self::Context(_)=>Input::Context,Self::Ready(_,_)=>Input::Prologue,
            Self::Traffic(t)=>t.value().channel()}
    }
    pub fn lower(self)->(out:Reply) ensures out.public()==self.public(),{
        match self{Self::Start(b)=>Reply::Start(b),Self::Context(b)=>Reply::Context(b),Self::Ready(a,b)=>Reply::Ready(a,b),
            Self::Traffic(t)=>Reply::Traffic(t.into_fields())}
    }
}
pub open spec fn observed(r:Option<GameReply>)->Option<Output>{
    match r{Some(x)=>Some(x.public()),None=>None}
}
pub open spec fn admissible(ch:Input,x:Output)->bool {
    match x {
        Output::Start(_)=>ch==Input::Start,Output::Context(_)=>ch==Input::Context,
        Output::Ready(a,b)=>ch==Input::Prologue && complete_frame(a) && complete_frame(b),
        Output::Traffic(xs)=>query_driver::traffic(ch)
            && forall|i:int|0<=i<xs.len() ==> #[trigger]xs[i].len()<=u32::MAX,
    }
}
pub open spec fn field_bytes(xs:Seq<Bytes>)->Bytes decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{packet_game::packet_frame(xs[0])+field_bytes(xs.skip(1))}
}
pub open spec fn parse_fields(w:Bytes)->Option<Seq<Bytes>> decreases w.len(){
    if w.len()==0{Some(Seq::empty())} else {
        let n=first_size(w);
        if w.len()<4 || n<4 || n>w.len(){None}
        else{match parse_fields(w.skip(n)){
            Some(xs)=>Some(seq![w.subrange(4,n)]+xs),None=>None}}
    }
}
pub proof fn field_roundtrip(xs:Seq<Bytes>)
    requires forall|i:int|0<=i<xs.len() ==> #[trigger]xs[i].len()<=u32::MAX,
    ensures parse_fields(field_bytes(xs))==Some(xs),
    decreases xs.len(),
{
    if xs.len()>0{
        let a=xs[0];let tail=xs.skip(1);let frame=packet_game::packet_frame(a);
        let rest=field_bytes(tail);let w=frame+rest;
        source_frame(a);
        assert forall|i:int|0<=i<tail.len() implies #[trigger]tail[i].len()<=u32::MAX by {assert(tail[i]==xs[i+1]);}
        field_roundtrip(tail);
        assert(first_size(w)==first_size(frame));
        assert(w.skip(frame.len() as int) =~= rest);
        assert(w.subrange(4,frame.len() as int) =~= a);
        assert(seq![a]+tail =~= xs);
    }
}
pub open spec fn pack(x:Output)->Bytes{
    match x{Output::Start(b)|Output::Context(b)=>b,Output::Ready(a,b)=>a+b,Output::Traffic(xs)=>field_bytes(xs)}
}
pub open spec fn unpack(ch:Input,w:Bytes)->Option<Output>{
    match ch{
        Input::Start=>Some(Output::Start(w)),Input::Context=>Some(Output::Context(w)),
        Input::Prologue=>match pair(w){Some((a,b))=>Some(Output::Ready(a,b)),None=>None},
        _=>match parse_fields(w){Some(xs)=>Some(Output::Traffic(xs)),None=>None},
    }
}
pub open spec fn encode(x:Option<Output>)->Option<Bytes>{
    match x{None=>None,Some(o)=>Some(pack(o))}
}
// Invalid byte encodings differ from actual silence.
pub open spec fn decode(ch:Input,w:Option<Bytes>)->Option<Option<Output>>{
    match w{None=>Some(None),Some(b)=>match unpack(ch,b){Some(o)=>Some(Some(o)),None=>None}}
}
pub proof fn traffic_bytes(a:TrafficFields)
    requires forall|i:int|0<=i<a.fields().len() ==> #[trigger]a.fields()[i].len()<=u32::MAX,
    ensures parse_fields(field_bytes(a.fields()))==Some(a.fields()),
        traffic_read(a.channel(),parse_fields(field_bytes(a.fields())).unwrap())==Some(a),
{field_roundtrip(a.fields());traffic_roundtrip(a);}

pub proof fn lossless(ch:Input,x:Option<Output>)
    requires x.is_some() ==> admissible(ch,x.unwrap()),
    ensures decode(ch,encode(x))==Some(x),
{
    if let Some(o)=x{match o{
        Output::Ready(a,b)=>two_frames(a,b),Output::Traffic(xs)=>field_roundtrip(xs),_=>{}
    }}
}

// Decode an actual challenger return, with the exact constructor and all
// fields of every represented traffic result. The call supplies its channel.
pub proof fn original(ch:Input,r:&GameReply)
    requires r.channel()==ch,admissible(ch,r.public()),
    ensures decode(ch,Some(pack(r.public())))==Some(Some(r.public())),
        match r{GameReply::Traffic(t)=>traffic_read(ch,parse_fields(pack(r.public())).unwrap())==Some(t.value()),_=>true},
{
    lossless(ch,Some(r.public()));
    if let GameReply::Traffic(t)=r{traffic_bytes(t.value());}
}

fn append_fields(xs:&[Vec<u8>])->(out:Vec<u8>)
    requires forall|i:int|0<=i<xs.len() ==> #[trigger]xs@[i]@.len()<=u32::MAX,
    ensures out@==field_bytes(xs@.map(|_:int,v:Vec<u8>|v@)),
{
    let ghost fields=xs@.map(|_:int,v:Vec<u8>|v@);
    let mut out=Vec::new();
    assert(fields.skip(0) =~= fields);
    assert forall|j:int|0<=j<xs.len() implies (#[trigger]xs@[j])@==fields[j] && fields[j].len()<=u32::MAX by {
        assert(xs@[j]@.len()<=u32::MAX);
    }
    for i in 0..xs.len()
        invariant fields.len()==xs.len(),
            fields==xs@.map(|_:int,v:Vec<u8>|v@),
            forall|j:int|0<=j<fields.len() ==> #[trigger]fields[j].len()<=u32::MAX,
            out@+field_bytes(fields.skip(i as int))==field_bytes(fields),
    {
        let field=&xs[i];
        assert(field@==fields[i as int]);
        let mut head=[0u8;4];
        offer::write_word(&mut head,0,field.len() as u32);
        assert(head@.subrange(0,4) =~= head@);
        let ghost old=out@;
        assert(fields.skip(i as int).skip(1) =~= fields.skip(i as int+1));
        out.extend_from_slice(&head);out.extend_from_slice(field);
        assert(out@+field_bytes(fields.skip(i as int+1)) =~=
            old+(packet_game::packet_frame(fields[i as int])+field_bytes(fields.skip(i as int+1))));
    }
    assert(fields.skip(fields.len() as int) =~= Seq::<Bytes>::empty());
    out
}
pub fn serialize(ch:Input,r:Reply)->(out:Vec<u8>)
    requires admissible(ch,r.public()),
    ensures out@==pack(r.public()),unpack(ch,out@)==Some(r.public()),
{
    let ghost original=r.public();
    proof{lossless(ch,Some(original));assert(unpack(ch,pack(original))==Some(original));}
    let out=match r {
        Reply::Start(x)|Reply::Context(x)=>x,
        Reply::Ready(mut first,second)=>{first.extend_from_slice(&second);first},
        Reply::Traffic(xs)=>{
            assert forall|i:int|0<=i<xs.len() implies #[trigger]xs@[i]@.len()<=u32::MAX by {
                let fs=xs@.map(|_:int,v:Vec<u8>|v@);assert(fs[i].len()<=u32::MAX);
            }
            append_fields(&xs)
        },
    };
    assert(out@==pack(original));
    out
}

pub enum Decoded {Invalid,Silent,Present(Reply)}
impl Decoded {
    pub open spec fn value(&self)->Option<Option<Output>>{
        match self{Self::Invalid=>None,Self::Silent=>Some(None),Self::Present(r)=>Some(Some(r.public()))}
    }
}
fn copy_bytes(raw:&[u8])->(out:Vec<u8>) ensures out@==raw@,{
    let mut out=Vec::new();out.extend_from_slice(raw);out
}
// Invariant for the linear parser. It performs one public header read per
// field and copies every payload once. Empty fields count as present fields.
pub fn deserialize(ch:Input,wire:Option<Vec<u8>>)->(out:Decoded)
    ensures out.value()==decode(ch,pe::bytes(wire)),
{
    let bytes=match wire{Some(w)=>w,None=>return Decoded::Silent};
    match ch{
        Input::Start=>Decoded::Present(Reply::Start(bytes)),Input::Context=>Decoded::Present(Reply::Context(bytes)),
        Input::Prologue=>match split(&bytes){
            None=>Decoded::Invalid,
            Some(i)=>Decoded::Present(Reply::Ready(copy_bytes(&bytes[..i]),copy_bytes(&bytes[i..]))),
        },
        _=>{
            let mut fields:Vec<Vec<u8>>=Vec::new();let mut i=0usize;
            assert(bytes@.skip(0) =~= bytes@);
            assert(query_driver::traffic(ch));
            while i<bytes.len()
                invariant i<=bytes.len(),query_driver::traffic(ch),pe::bytes(wire)==Some(bytes@),
                    parse_fields(bytes@)==match parse_fields(bytes@.skip(i as int)){
                        None=>None,Some(xs)=>Some(fields@.map(|_:int,v:Vec<u8>|v@)+xs)},
                decreases bytes.len()-i,
            {
                let ghost rest=bytes@.skip(i as int);
                if bytes.len()-i<4{return Decoded::Invalid;}
                let n=offer::read_word(&bytes,i) as usize;
                assert(first_size(rest)==4+n);
                if n>bytes.len()-i-4{return Decoded::Invalid;}
                let end=i+4+n;
                let b=copy_bytes(&bytes[i+4..end]);
                assert(rest.skip(4+n as int) =~= bytes@.skip(end as int));
                assert(rest.subrange(4,4+n as int) =~= b@);
                let ghost old=fields@.map(|_:int,v:Vec<u8>|v@);
                fields.push(b);
                assert(fields@.map(|_:int,v:Vec<u8>|v@) =~= old.push(b@));
                proof{if let Some(xs)=parse_fields(bytes@.skip(end as int)){
                    assert(old+(seq![b@]+xs) =~= old.push(b@)+xs);
                }}
                i=end;
            }
            assert(bytes@.skip(i as int) =~= Seq::<u8>::empty());
            Decoded::Present(Reply::Traffic(fields))
        }
    }
}

pub type Game<G>=spec_fn(G,Wire,u64)->(G,Option<Output>);
pub trait PublicPort{
    type State;
    spec fn state(&self)->Self::State;
    spec fn invocations(&self)->Seq<Wire>;
    spec fn game()->Game<Self::State>;
    // The typed public game chooses outputs in the domain of its channel.
    proof fn channel(g:Self::State,w:Wire,k:u64)
        ensures Self::game()(g,w,k).1.is_some() ==> admissible(w.call.channel,Self::game()(g,w,k).1.unwrap());
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,coin:u64)->(out:Option<GameReply>)
        requires address==pe::destination(call),
        ensures final(self).invocations()==old(self).invocations().push(Wire{call,address,body:args.value()}),
            (final(self).state(),observed(out))==Self::game()(old(self).state(),Wire{call,address,body:args.value()},coin),
            out.is_some() ==> admissible(call.channel,out.unwrap().public()) && out.unwrap().channel()==call.channel;
}
pub open spec fn adapted<G>(typed:Game<G>)->pe::PacketOracle<G,u64>{
    |g:G,w:Wire,k:u64| { let (next,r)=typed(g,w,k); (next,encode(r)) }
}
pub struct Adapter<P:PublicPort>{pub inner:P}
impl<P:PublicPort> PacketPort for Adapter<P>{
    type State=P::State;
    open spec fn state(&self)->P::State{self.inner.state()}
    open spec fn invocations(&self)->Seq<Wire>{self.inner.invocations()}
    open spec fn game()->pe::PacketOracle<P::State,u64>{adapted(P::game())}
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,coin:u64)->(result:Option<Vec<u8>>){
        match self.inner.invoke(call,address,args,coin){
            Some(r)=>{proof{original(call.channel,&r);}Some(serialize(call.channel,r.lower()))},None=>None
        }
    }
}

pub type Event=(Wire,Option<Output>);
pub open spec fn publish(e:Event)->Published { Published{wire:e.0,reply:encode(e.1)} }
pub open spec fn read(row:Published)->Option<Event>{
    match decode(row.wire.call.channel,row.reply){Some(r)=>Some((row.wire,r)),None=>None}
}
pub open spec fn recover(rows:Seq<Published>)->Seq<Option<Event>>{
    rows.map(|_:int,row:Published|read(row))
}
// Replay uses genuine answers on the same calls and the same sealed word stack,
// including an attempted invocation returning silence.
pub open spec fn run<G>(game:Game<G>,s:Seed<G>,wires:Seq<Wire>)->(Seed<G>,Seq<Event>)
    decreases wires.len(),
{
    if wires.len()==0{(s,Seq::empty())}else{
        let (prev,events)=run(game,s,wires.drop_last());let w=wires.last();let words=prev.words;
        let (inner,r)=game(prev.inner,w,if words.len()>0{words.last()}else{0u64});
        (Seed{inner,words:if words.len()>0{words.drop_last()}else{words}},events.push((w,r)))
    }
}
pub proof fn history<P:PublicPort>(s:Seed<P::State>,rows:Seq<Published>)
    requires pc::evolution(adapted(P::game()),s,rows).1,
    ensures ({
        let (end,events)=run(P::game(),s,pc::wires(rows));
        &&& end==pc::evolution(adapted(P::game()),s,rows).0
        &&& rows==events.map(|_:int,e:Event|publish(e))
        &&& recover(rows)==events.map(|_:int,e:Event|Some(e))
        &&& events.len()==rows.len()
        &&& forall|i:int|0<=i<rows.len() ==> read(#[trigger]rows[i])==Some(events[i])
    }),
    decreases rows.len(),
{
    let wires=pc::wires(rows);
    if rows.len()>0{
        let prefix=rows.drop_last();let row=rows.last();let w=row.wire;
        assert(wires.drop_last() =~= pc::wires(prefix));
        history::<P>(s,prefix);
        let (prev,events)=run(P::game(),s,wires.drop_last());
        let k=if prev.words.len()>0{prev.words.last()}else{0u64};
        let reply=P::game()(prev.inner,w,k).1;
        P::channel(prev.inner,w,k);lossless(w.call.channel,reply);
        assert(row==publish((w,reply)));
        assert(read(row)==Some((w,reply)));
        let with=events.push((w,reply));
        assert(events.len()==prefix.len());
        assert(prefix==events.map(|_:int,e:Event|publish(e)));
        assert(recover(prefix)==events.map(|_:int,e:Event|Some(e)));
        assert forall|i:int|0<=i<rows.len() implies read(#[trigger]rows[i])==Some(with[i]) && rows[i]==publish(with[i]) by {
            if i<events.len(){
                assert(rows[i]==prefix[i]);
                assert(prefix[i]==events.map(|_:int,e:Event|publish(e))[i]);
                assert(recover(prefix)[i]==events.map(|_:int,e:Event|Some(e))[i]);
            }else{assert(i==rows.len()-1);}
        }
        assert(rows =~= with.map(|_:int,e:Event|publish(e)));
        assert(recover(rows) =~= with.map(|_:int,e:Event|Some(e)));
    }else{
        assert(wires.len()==0);
        assert(rows =~= Seq::<Event>::empty().map(|_:int,e:Event|publish(e)));
        assert(recover(rows) =~= Seq::<Event>::empty().map(|_:int,e:Event|Some(e)));
    }
}
pub proof fn observer<P:PublicPort,T>(s:Seed<P::State>,rows:Seq<Published>,test:spec_fn(Seq<Event>)->T)
    requires pc::evolution(adapted(P::game()),s,rows).1,
    ensures test(recover(rows).map(|_:int,e:Option<Event>|e.unwrap()))==test(run(P::game(),s,pc::wires(rows)).1),
{
    history::<P>(s,rows);
    assert(recover(rows).map(|_:int,e:Option<Event>|e.unwrap()) =~= run(P::game(),s,pc::wires(rows)).1);
}

// Instantiates the selected c_context_ready constructor after interpreting
// packet_frame with the measured source encoder. Both source frames are valid
// by construction on its u32 payload domain.
pub proof fn process_ready(challenge:Bytes,offer_body:Bytes)
    requires challenge.len()<=u32::MAX,offer_body.len()<=u32::MAX,
    ensures ({
        let first=packet_game::packet_frame(challenge);let second=packet_game::packet_frame(offer_body);
        let answer=Output::Ready(first,second);
        &&& admissible(Input::Prologue,answer)
        &&& decode(Input::Prologue,Some(first+second))==Some(Some(answer))
        &&& first.skip(4)==challenge && second.skip(4)==offer_body
    }),
{
    source_frame(challenge);source_frame(offer_body);
    two_frames(packet_game::packet_frame(challenge),packet_game::packet_frame(offer_body));
}

pub open spec fn ready(o:&Offered)->Output {
    Output::Ready(packet_game::packet_frame(o.claim.challenge@),packet_game::packet_frame(o.bytes@))
}
// An actual successful byte comparison characterizes BOTH returned public
// fields. The prologue supplied by the caller is never used to synthesize them.
pub proof fn agrees(o:&Offered,r:Option<Output>)
    requires o.bytes@.len()<=u32::MAX,r.is_some() ==> admissible(Input::Prologue,r.unwrap()),
    ensures (encode(r)==Some(pc::ready_bytes(o))) <==> r==Some(ready(o)),
{
    process_ready(o.claim.challenge@,o.bytes@);lossless(Input::Prologue,r);
}

// Characterize the indexed original typed response at the bootstrap's Ready
// terminal. Its wire, challenge, offer, and returned frames have common origin.
pub proof fn bootstrap_ready<P:PublicPort,I:pc::Issuer>(mode:pc::Mode,o:&Offered,j:&pc::Journal<P::State>,
    book:&pc::Challenges,prior:Seq<[u8;32]>,challenge:Bytes,deployment:[[u8;32];4],request:u32,response:u32)
    requires pc::evolution(adapted(P::game()),j.seed@,j.rows@).1,
        pc::report::<I,P::State>(mode,&pc::Status::Ready(*o),j,book,prior,challenge,deployment,request,response),
    ensures ({
        let rows=j.rows@;let k=mode.before_context() as int;
        let (end,events)=run(P::game(),j.seed@,pc::wires(rows));
        &&& end==pc::evolution(adapted(P::game()),j.seed@,rows).0
        &&& events.len()==k+2 && events[k].1==Some(Output::Context(o.claim.key@))
        &&& events[k+1]==(rows[k+1].wire,Some(ready(o)))
        &&& events[k+1].0.body==pe::arguments::Value::Prologue(o.claim.binding@,challenge,o.bytes@)
        &&& events[k+1].0.call==pc::ask(Input::Prologue,o.claim.context)
    }),
{
    let rows=j.rows@;let k=mode.before_context() as int;
    history::<P>(j.seed@,rows);
    let events=run(P::game(),j.seed@,pc::wires(rows)).1;
    process_ready(o.claim.challenge@,o.bytes@);
    assert(read(rows[k])==Some(events[k]));
    assert(read(rows[k+1])==Some(events[k+1]));
}

proof fn block(h:Seq<multi_context::Attempt>,i:int)
    requires 0<=i<h.len(),
    ensures ({
        let offset=multi_context::packets(h.take(i)).len() as int;
        let rows=h[i].history.rows();let ps=multi_context::packets(h);
        &&& offset+rows.len()<=ps.len()
        &&& ps.subrange(offset,offset+rows.len())==rows
    }),
    decreases h.len(),
{
    let tail=h.last().history.rows();let pre=h.drop_last();let base=multi_context::packets(pre);
    let ps=multi_context::packets(h);
    if i+1==h.len(){
        assert(h.take(i) =~= pre);
        assert(ps.subrange(base.len() as int,ps.len() as int) =~= tail);
    }else{
        block(pre,i);
        assert(h.take(i) =~= pre.take(i));
        let start=multi_context::packets(pre.take(i)).len() as int;let end=start+h[i].history.rows().len();
        assert(ps.subrange(start,end) =~= base.subrange(start,end));
    }
}

// The original #305 physical and per-attempt facts are discharged by its
// executable public-policy loop, including when a later attempt closes the run.
pub proof fn sequence<P:PublicPort,I:pc::Issuer>(h:Seq<multi_context::Attempt>,s0:query_driver::Snapshot,
    q0:Seq<Call>,w0:Seq<Wire>,g0:Seed<P::State>,s:query_driver::Snapshot,q:Seq<Call>,w:Seq<Wire>,g:Seed<P::State>,i:int)
    requires multi_context::physical::<Adapter<P>>(h,s0,q0,w0,g0,s,q,w,g),multi_context::sourced::<I>(h),
        0<=i<h.len(),h[i].status is Ready,
    ensures ({
        let ps=multi_context::packets(h);let (end,events)=run(P::game(),g0,pc::wires(ps));
        let off=multi_context::packets(h.take(i)).len() as int+multi_context::mode(i).before_context();
        let o=h[i].status->Ready_0;
        &&& end==g && events.len()==multi_context::charge(h)
        &&& g.words==g0.words.take((g0.words.len()-events.len()) as int)
        &&& w==w0+events.map(|_:int,e:Event|e.0) && q==q0+events.map(|_:int,e:Event|e.0.call)
        &&& recover(ps)==events.map(|_:int,e:Event|Some(e))
        &&& events[off].1==Some(Output::Context(o.claim.key@))
        &&& events[off+1].0.call==pc::ask(Input::Prologue,o.claim.context)
        &&& events[off+1].0.body==pe::arguments::Value::Prologue(o.claim.binding@,h[i].request.challenge@,o.bytes@)
        &&& events[off+1].1==Some(ready(&o))
    }),
{
    let ps=multi_context::packets(h);let rows=h[i].history.rows();let o=h[i].status->Ready_0;
    let start=multi_context::packets(h.take(i)).len() as int;let k=multi_context::mode(i).before_context() as int;
    let events=run(P::game(),g0,pc::wires(ps)).1;
    history::<P>(g0,ps);block(h,i);
    assert(multi_context::per::<I>(i,h[i]));
    assert(events.map(|_:int,e:Event|e.0) =~= pc::wires(ps));
    assert(events.map(|_:int,e:Event|e.0.call) =~= pc::calls(ps));
    assert(rows[k]==ps[start+k]);assert(rows[k+1]==ps[start+k+1]);
    assert(read(ps[start+k])==Some(events[start+k]));
    assert(read(ps[start+k+1])==Some(events[start+k+1]));
    assert(read(rows[k])==Some(events[start+k]));
    assert(read(rows[k+1])==Some(events[start+k+1]));
    process_ready(o.claim.challenge@,o.bytes@);
}
}
}
