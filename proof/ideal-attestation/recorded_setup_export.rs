// Schema for the public record of one actual sequential setup.
pub mod recorded_setup_export {
use super::*;
use multi_context as mc;
use public_context as pc;
use sequential_driver as seq;
use packet_environment::{self as pe,PacketPort,arguments::{Value,Arguments}};
use query_driver::{Call,Command,Action,Address,Input,Feedback};
use unconditioned_runtime::Gate;
verus! {

pub open spec fn channel(n:u128)->Input{
    match n{
        0=>Input::Start,1=>Input::Context,2=>Input::Prologue,3=>Input::ResponderFlight,4=>Input::ResponderReceive,
        5=>Input::ResponderSend,6=>Input::InitiatorFirst,7=>Input::InitiatorFinish,8=>Input::InitiatorSend,_=>Input::InitiatorReceive
    }
}
pub open spec fn channel_tag(c:Input)->u128{
    match c{
        Input::Start=>0,Input::Context=>1,Input::Prologue=>2,Input::ResponderFlight=>3,Input::ResponderReceive=>4,
        Input::ResponderSend=>5,Input::InitiatorFirst=>6,Input::InitiatorFinish=>7,Input::InitiatorSend=>8,Input::InitiatorReceive=>9
    }
}
fn channel_id(c:Input)->(n:u128) ensures n<10,channel(n)==c,n==channel_tag(c),{
    match c{
        Input::Start=>0,Input::Context=>1,Input::Prologue=>2,Input::ResponderFlight=>3,Input::ResponderReceive=>4,
        Input::ResponderSend=>5,Input::InitiatorFirst=>6,Input::InitiatorFinish=>7,Input::InitiatorSend=>8,Input::InitiatorReceive=>9
    }
}
pub open spec fn feedback(n:u128)->Feedback{match n{0=>Feedback::Output,1=>Feedback::Leaked,_=>Feedback::Abandon}}
pub open spec fn feedback_tag(f:Feedback)->u128{match f{Feedback::Output=>0,Feedback::Leaked=>1,Feedback::Abandon=>2}}
fn feedback_id(f:Feedback)->(n:u128) ensures n<3,feedback(n)==f,n==feedback_tag(f),{
    match f{Feedback::Output=>0,Feedback::Leaked=>1,Feedback::Abandon=>2}
}
pub open spec fn cmd(a:[u128;4])->Command{
    match a[0]{
        0=>Command::Epoch,1=>Command::Attempt(a[2] as usize),2=>Command::Ask(channel(a[1]),a[2] as usize),
        _=>Command::Feedback(channel(a[1]),a[2] as usize,feedback(a[3]))
    }
}
pub open spec fn action(a:[u128;4])->Action{
    match a[0]{0=>Action::Refused,1=>Action::Enrolled(a[2] as usize),2=>Action::Recorded,
        _=>Action::Forward(Call{channel:channel(a[1]),context:a[2] as usize,session:a[3] as usize})}
}
pub type Order=([u128;4],[u128;4]);
pub open spec fn order(o:Order)->(Command,Action){(cmd(o.0),action(o.1))}
pub open spec fn order_form(item:(Command,Action))->Order{
    let c=match item.0{Command::Epoch=>[0,0,0,0],Command::Attempt(k)=>[1,0,k as u128,0],
        Command::Ask(ch,k)=>[2,channel_tag(ch),k as u128,0],
        Command::Feedback(ch,k,f)=>[3,channel_tag(ch),k as u128,feedback_tag(f)]};
    let a=match item.1{Action::Refused=>[0,0,0,0],Action::Enrolled(k)=>[1,0,k as u128,0],Action::Recorded=>[2,0,0,0],
        Action::Forward(k)=>[3,channel_tag(k.channel),k.context as u128,k.session as u128]};
    (c,a)
}
fn order_row(item:(Command,Action))->(out:Order) ensures order(out)==item,out==order_form(item),{
    let c=match item.0{Command::Epoch=>[0,0,0,0],Command::Attempt(k)=>[1,0,k as u128,0],
        Command::Ask(ch,k)=>[2,channel_id(ch),k as u128,0],
        Command::Feedback(ch,k,f)=>[3,channel_id(ch),k as u128,feedback_id(f)]};
    let a=match item.1{Action::Refused=>[0,0,0,0],Action::Enrolled(k)=>[1,0,k as u128,0],Action::Recorded=>[2,0,0,0],
        Action::Forward(k)=>[3,channel_id(k.channel),k.context as u128,k.session as u128]};
    (c,a)
}
pub open spec fn address(a:[u128;4])->Address{
    match a[0]{0=>Address::Root,1=>Address::Context(a[1]),2=>Address::Session(a[1],a[2]),_=>Address::Message(a[1],a[2],a[3])}
}
pub open spec fn address_form(a:Address)->[u128;4]{
    match a{Address::Root=>[0,0,0,0],Address::Context(x)=>[1,x,0,0],
        Address::Session(x,y)=>[2,x,y,0],Address::Message(x,y,z)=>[3,x,y,z]}
}
pub open spec fn call_form(c:Call)->[u128;3]{[channel_tag(c.channel),c.context as u128,c.session as u128]}
fn address_row(call:Call)->(out:[u128;4])
    ensures address(out)==pe::destination(call),out==address_form(pe::destination(call)),
{
    match call.address(){Address::Root=>[0,0,0,0],Address::Context(x)=>[1,x,0,0],
        Address::Session(x,y)=>[2,x,y,0],Address::Message(x,y,z)=>[3,x,y,z]}
}

// The arguments field remains the existing typed public sum, including a
// received counter, key and complete byte strings wherever the call selects them.
pub struct Packet{pub call:[u128;3],pub address:[u128;4],pub args:Arguments,pub reply:Option<Vec<u8>>}
impl Packet{
    pub open spec fn read(&self)->pc::Published{
        let c=self.call;
        pc::Published{wire:pe::Wire{call:Call{channel:channel(c[0]),context:c[1] as usize,session:c[2] as usize},
            address:address(self.address),body:self.args.value()},reply:pe::bytes(self.reply)}
    }
}
fn packet(o:pc::Observation)->(out:Packet) ensures out.read()==o.row(),out.call==call_form(o.row().wire.call),
    out.address==address_form(o.row().wire.address),{
    let c=o.call;
    Packet{call:[channel_id(c.channel),c.context as u128,c.session as u128],address:address_row(c),args:o.body,reply:o.reply}
}

pub open spec fn result(n:u8)->mc::ResultCode{
    match n{
        0=>mc::ResultCode::InvalidLimits,1=>mc::ResultCode::ConfigurationMismatch,2=>mc::ResultCode::MalformedChallenge,
        3=>mc::ResultCode::StartRefused,4=>mc::ResultCode::StartSilent,5=>mc::ResultCode::StartFeedback,
        6=>mc::ResultCode::EpochRefused,7=>mc::ResultCode::ContextRefused,8=>mc::ResultCode::ContextSilent,
        9=>mc::ResultCode::MalformedKey,10=>mc::ResultCode::ContextFeedback,11=>mc::ResultCode::Denied,
        12=>mc::ResultCode::IssueFailed,13=>mc::ResultCode::BadEvidence,14=>mc::ResultCode::PrologueRefused,
        15=>mc::ResultCode::PrologueSilent,16=>mc::ResultCode::MalformedReady,17=>mc::ResultCode::PrologueFeedback,_=>mc::ResultCode::Ready,
    }
}
pub open spec fn result_tag(r:mc::ResultCode)->u8{match r{
mc::ResultCode::InvalidLimits=>0,
mc::ResultCode::ConfigurationMismatch=>1,
mc::ResultCode::MalformedChallenge=>2,
mc::ResultCode::StartRefused=>3,
mc::ResultCode::StartSilent=>4,
mc::ResultCode::StartFeedback=>5,
mc::ResultCode::EpochRefused=>6,
mc::ResultCode::ContextRefused=>7,
mc::ResultCode::ContextSilent=>8,
mc::ResultCode::MalformedKey=>9,
mc::ResultCode::ContextFeedback=>10,
mc::ResultCode::Denied=>11,
mc::ResultCode::IssueFailed=>12,
mc::ResultCode::BadEvidence=>13,
mc::ResultCode::PrologueRefused=>14,
mc::ResultCode::PrologueSilent=>15,
mc::ResultCode::MalformedReady=>16,
mc::ResultCode::PrologueFeedback=>17,
mc::ResultCode::Ready=>18,
}}
fn status(s:pc::Status)->(out:(u8,Option<pc::Offered>))
    ensures out.0<=18,result(out.0)==mc::code(&s),out.0==result_tag(mc::code(&s)),out.1==s.offered(),
{
    match s{
        pc::Status::InvalidLimits=>(0,None),pc::Status::ConfigurationMismatch=>(1,None),pc::Status::MalformedChallenge=>(2,None),
        pc::Status::StartRefused=>(3,None),pc::Status::StartSilent=>(4,None),pc::Status::StartFeedback=>(5,None),
        pc::Status::EpochRefused=>(6,None),pc::Status::ContextRefused=>(7,None),pc::Status::ContextSilent=>(8,None),
        pc::Status::MalformedKey=>(9,None),pc::Status::ContextFeedback=>(10,None),pc::Status::Denied=>(11,None),
        pc::Status::IssueFailed=>(12,None),pc::Status::BadEvidence=>(13,None),pc::Status::PrologueRefused(o)=>(14,Some(o)),
        pc::Status::PrologueSilent(o)=>(15,Some(o)),pc::Status::MalformedReady(o)=>(16,Some(o)),
        pc::Status::PrologueFeedback(o)=>(17,Some(o)),pc::Status::Ready(o)=>(18,Some(o)),
    }
}
pub struct Attempt{
    pub request:mc::Request,pub result:u8,pub offer:Option<pc::Offered>,pub orders:Vec<Order>,pub packets:Vec<Packet>,
}
impl Attempt{
    pub open spec fn read(&self)->mc::PublicAttempt{
        mc::PublicAttempt{challenge:self.request.challenge@,deployment:self.request.deployment,request:self.request.request,
            response:self.request.response,result:result(self.result),offer:match self.offer{None=>None,Some(o)=>Some((o.claim,o.bytes@))},
            orders:self.orders@.map(|_:int,o:Order|order(o)),packets:self.packets@.map(|_:int,p:Packet|p.read())}
    }
}

pub type Codes=(u8,Seq<Order>,Seq<([u128;3],[u128;4])>);
pub open spec fn encoded(a:&Attempt)->Codes{
    (a.result,a.orders@,a.packets@.map(|_:int,p:Packet|(p.call,p.address)))
}
pub open spec fn normalized(a:mc::PublicAttempt)->Codes{
    (result_tag(a.result),a.orders.map(|_:int,x:(Command,Action)|order_form(x)),
        a.packets.map(|_:int,p:pc::Published|(call_form(p.wire.call),address_form(p.wire.address))))
}
fn attempt(a:mc::Attempt)->(out:Attempt) ensures out.read()==mc::projection(a),encoded(&out)==normalized(mc::projection(a)),{
    let mut orders=Vec::new();
    for i in 0..a.history.events.len()
        invariant orders.len()==i,
            forall|j:int|0<=j<i ==> order(#[trigger]orders@[j])==a.history.events@[j] && orders@[j]==order_form(a.history.events@[j]),
    { orders.push(order_row(a.history.events[i])); }
    let ghost ps=a.history.packets@;
    let mut work=a.history.packets;work.as_mut_slice().reverse();
    let mut packets:Vec<Packet>=Vec::new();
    while work.len()>0
        invariant work.len()+packets.len()==ps.len(),
            forall|i:int|0<=i<work.len() ==> (#[trigger]work@[i])==ps[ps.len()-1-i],
            forall|i:int|0<=i<packets.len() ==> (#[trigger]packets@[i]).read()==ps[i].row()
                && packets@[i].call==call_form(ps[i].row().wire.call) && packets@[i].address==address_form(ps[i].row().wire.address),
        decreases work.len(),
    {
        let o=work.pop().unwrap();packets.push(packet(o));
    }
    let (r,offer)=status(a.status);
    assert(orders@.map(|_:int,o:Order|order(o)) =~= a.history.events@);
    assert(packets@.map(|_:int,p:Packet|p.read()) =~= a.history.rows());
    assert(orders@ =~= a.history.events@.map(|_:int,x:(Command,Action)|order_form(x)));
    assert(packets@.map(|_:int,p:Packet|(p.call,p.address)) =~=
        a.history.rows().map(|_:int,p:pc::Published|(call_form(p.wire.call),address_form(p.wire.address))));
    Attempt{request:a.request,result:r,offer,orders,packets}
}

pub trait LabelCodec<V> {
    spec fn bytes(x:V)->Bytes;
    spec fn item(b:Bytes)->Option<V>;
    fn encode(x:&V)->(b:Vec<u8>) ensures b@==Self::bytes(*x),Self::item(b@)==Some(*x);
}
pub struct U16;
impl LabelCodec<u16> for U16{
    open spec fn bytes(x:u16)->Bytes{seq![(x/256) as u8,(x%256) as u8]}
    open spec fn item(b:Bytes)->Option<u16>{
        if b.len()==2{Some((b[0] as int*256+b[1] as int) as u16)}else{None}
    }
    fn encode(x:&u16)->(b:Vec<u8>){
        let hi=(*x/256) as u8;let lo=(*x%256) as u8;
        let mut b=Vec::new();b.push(hi);b.push(lo);assert(b@ =~= Self::bytes(*x));b
    }
}
pub open spec fn end_tag(e:mc::End)->u8{match e{mc::End::Limit=>0,mc::End::Policy=>1,mc::End::Terminal=>2}}
pub open spec fn end(n:u8)->mc::End{match n{0=>mc::End::Limit,1=>mc::End::Policy,_=>mc::End::Terminal}}
pub struct Document{
    pub attempts:Vec<Attempt>,pub end:u8,pub history:Vec<Vec<u8>>,pub handoff:bool,
}
impl Document{
    pub open spec fn visible(&self)->seq::PublicHistory{
        seq::PublicHistory{end:end(self.end),attempts:self.attempts@.map(|_:int,a:Attempt|a.read())}
    }
    pub open spec fn label<V,C:LabelCodec<V>>(&self)->Seq<V>{
        self.history@.map(|_:int,b:Vec<u8>|C::item(b@).unwrap())
    }
    pub open spec fn encodes<V,C:LabelCodec<V>>(&self,h:seq::PublicHistory,label:Seq<V>,gate:bool)->bool{
        &&& self.visible()==h && self.label::<V,C>()==label && self.handoff==gate
        &&& self.end==end_tag(h.end)
        &&& self.attempts@.map(|_:int,a:Attempt|encoded(&a))==h.attempts.map(|_:int,a:mc::PublicAttempt|normalized(a))
        &&& self.history@.len()==label.len()
        &&& forall|i:int|0<=i<label.len() ==> #[trigger]self.history@[i]@==C::bytes(label[i]) && C::item(self.history@[i]@)==Some(label[i])
    }
}
fn encode<V,F,R:Gate<V,F>,C:LabelCodec<V>>(t:mc::Transcript,history:&[V])->(out:Document)
    ensures out.encodes::<V,C>(seq::visible(&t),history@,R::handoff(history@)),
{
    let ghost original=t.attempts@;
    let mut work=t.attempts;work.as_mut_slice().reverse();
    let mut attempts:Vec<Attempt>=Vec::new();
    while work.len()>0
        invariant work.len()+attempts.len()==original.len(),
            forall|i:int|0<=i<work.len() ==> (#[trigger]work@[i])==original[original.len()-1-i],
            forall|i:int|0<=i<attempts.len() ==> (#[trigger]attempts@[i]).read()==mc::projection(original[i])
                && encoded(&attempts@[i])==normalized(mc::projection(original[i])),
        decreases work.len(),
    {let a=work.pop().unwrap();attempts.push(attempt(a));}
    let mut label:Vec<Vec<u8>>=Vec::new();
    for i in 0..history.len()
        invariant label.len()==i,
            forall|j:int|0<=j<i ==> (#[trigger]label@[j])@==C::bytes(history@[j]) && C::item(label@[j]@)==Some(history@[j]),
    {label.push(C::encode(&history[i]));}
    let tag=match t.end{mc::End::Limit=>0,mc::End::Policy=>1,mc::End::Terminal=>2};
    proof{R::public_input(history);}
    let out=Document{attempts,end:tag,history:label,handoff:R::open(history)};
    assert(out.visible().attempts =~= mc::public(original));
    assert(out.attempts@.map(|_:int,a:Attempt|encoded(&a)) =~=
        mc::public(original).map(|_:int,a:mc::PublicAttempt|normalized(a)));
    assert(out.label::<V,C>() =~= history@);
    out
}
pub fn acquire<V,F,P:PacketPort,I:pc::Issuer,R:Gate<V,F>,K:mc::Policy,L:seq::Label<V,F,R>,C:LabelCodec<V>>(
    e:usize,c:usize,policy:&K,limit:usize,issuer:&mut I,book:&mut pc::Challenges,port:P,words:Vec<u64>,
)->(out:(seq::Reached<V,P>,Document))
    requires port.invocations().len()==0,words.len()>=mc::reserve(limit as nat),
    ensures ({
        let (r,d)=out;
        &&& r.follows::<F,R,K,L>(policy,limit,e,c) && mc::sourced::<I>(r.record().attempts@)
        &&& r.seed()==(packet_reduction::Seed{inner:port.state(),words:words@})
        &&& d.encodes::<V,C>(seq::visible(&r.record()),r.row().start.0,R::handoff(r.row().start.0))
    }),
{
    let (r,t)=seq::acquire::<V,F,R,P,I,K,L>(e,c,policy,limit,issuer,book,port,words);
    let document=encode::<V,F,R,C>(t,r.public_label());
    (r,document)
}

pub struct Ticket<I:pc::Issuer,P:PacketPort>{
    pub authority:I,pub challenges:pc::Challenges,pub port:P,pub words:Vec<u64>,
}
pub open spec fn usable<I:pc::Issuer,P:PacketPort>(t:Ticket<I,P>,n:usize)->bool{
    t.port.invocations().len()==0 && t.words@.len()>=mc::reserve(n as nat)
}
pub struct Batch<V,P:PacketPort>{pub reached:Vec<seq::Reached<V,P>>,pub documents:Vec<Document>}
pub open spec fn paired<V,F,P:PacketPort,R:Gate<V,F>,C:LabelCodec<V>>(rs:Seq<seq::Reached<V,P>>,ds:Seq<Document>)->bool{
    rs.len()==ds.len() && forall|i:int|0<=i<rs.len()==>
        (#[trigger]ds[i]).encodes::<V,C>(seq::visible(&rs[i].record()),rs[i].row().start.0,R::handoff(rs[i].row().start.0))
}
pub fn collect<V,F,P:PacketPort,I:pc::Issuer,R:Gate<V,F>,K:mc::Policy,L:seq::Label<V,F,R>,C:LabelCodec<V>>(
    mut tickets:Vec<Ticket<I,P>>,policy:&K,limit:usize,e:usize,c:usize,
)->(out:Batch<V,P>)
    requires forall|i:int|0<=i<tickets.len() ==> usable(#[trigger]tickets@[i],limit),
    ensures out.reached.len()==tickets.len(),paired::<V,F,P,R,C>(out.reached@,out.documents@),
        forall|i:int|0<=i<tickets.len() ==> (#[trigger]out.reached@[i]).follows::<F,R,K,L>(policy,limit,e,c)
            && mc::sourced::<I>(out.reached@[i].record().attempts@)
            && out.reached@[i].seed()==(packet_reduction::Seed{inner:tickets@[i].port.state(),words:tickets@[i].words@}),
{
    let ghost xs=tickets@;
    tickets.as_mut_slice().reverse();
    let mut rs:Vec<seq::Reached<V,P>>=Vec::new();let mut ds:Vec<Document>=Vec::new();
    while tickets.len()>0
        invariant tickets.len()+rs.len()==xs.len(),rs.len()==ds.len(),
            forall|i:int|0<=i<tickets.len() ==> (#[trigger]tickets@[i])==xs[xs.len()-1-i],
            forall|i:int|0<=i<xs.len() ==> usable(#[trigger]xs[i],limit),
            forall|i:int|0<=i<rs.len() ==> (#[trigger]rs@[i]).follows::<F,R,K,L>(policy,limit,e,c)
                && mc::sourced::<I>(rs@[i].record().attempts@)
                && rs@[i].seed()==(packet_reduction::Seed{inner:xs[i].port.state(),words:xs[i].words@}),
            paired::<V,F,P,R,C>(rs@,ds@),
        decreases tickets.len(),
    {
        let mut t=tickets.pop().unwrap();let ghost before=rs@;let ghost exported=ds@;
        assert(t==xs[rs.len() as int]);
        let (r,d)=acquire::<V,F,P,I,R,K,L,C>(e,c,policy,limit,&mut t.authority,&mut t.challenges,t.port,t.words);
        rs.push(r);ds.push(d);
        assert forall|i:int|0<=i<rs.len() implies (#[trigger]ds@[i]).encodes::<V,C>(
            seq::visible(&rs@[i].record()),rs@[i].row().start.0,R::handoff(rs@[i].row().start.0)) by{
            if i<before.len(){assert(ds@[i]==exported[i]);assert(rs@[i]==before[i]);}
        }
    }
    Batch{reached:rs,documents:ds}
}

pub struct PublicRow<V>{pub transcript:seq::PublicHistory,pub history:Seq<V>,pub handoff:bool}
pub open spec fn public_row<V,C:LabelCodec<V>>(d:Document)->PublicRow<V>{
    PublicRow{transcript:d.visible(),history:d.label::<V,C>(),handoff:d.handoff}
}
pub open spec fn source_row<V,F,G,R:Gate<V,F>>(r:setup_population_application::Record<V,G>)->PublicRow<V>{
    PublicRow{transcript:r.history,history:r.start.0,handoff:R::handoff(r.start.0)}
}
pub open spec fn exported<X,V,C:LabelCodec<V>>(xs:Law<X>,ds:Seq<Document>)->Law<PublicRow<V>>{
    Seq::new(xs.len(),|i:int|(public_row::<V,C>(ds[i]),xs[i].1))
}
proof fn mapped<X,Y>(xs:Law<X>,f:spec_fn(X)->Y,t:spec_fn(Y)->nat)
    ensures pushforward(xs,f)==xs.map(|_:int,v:(X,nat)|(f(v.0),v.1)),
        expectation(pushforward(xs,f),t)==expectation(xs,|x:X|t(f(x))),
    decreases xs.len(),
{
    if xs.len()>0{
        let pre=xs.drop_last();mapped(pre,f,t);
        let ys=pushforward(xs,f);
        assert(ys.drop_last() =~= pushforward(pre,f));
        assert(ys =~= xs.map(|_:int,v:(X,nat)|(f(v.0),v.1))) by {
            assert forall|i:int|0<=i<xs.len() implies #[trigger]ys[i]==(f(xs[i].0),xs[i].1) by {
                if i<pre.len(){assert(ys[i]==pushforward(pre,f)[i]);}else{assert(xs[i]==xs.last());}
            }
        }
    }else{assert(pushforward(xs,f) =~= xs.map(|_:int,v:(X,nat)|(f(v.0),v.1)));}
}
// Literal row-by-row equality of the weighted public projections implies equal
// mass for every public histogram bin, including repeated and zero-weight entries.
pub proof fn histogram<X,V,F,P:PacketPort,R:Gate<V,F>,C:LabelCodec<V>>(
    xs:Law<X>,rs:Seq<seq::Reached<V,P>>,ds:Seq<Document>,test:spec_fn(PublicRow<V>)->nat)
    requires rs.len()==xs.len(),paired::<V,F,P,R,C>(rs,ds),
    ensures ({
        let original=setup_population_application::records(xs,rs);
        let from=|r:setup_population_application::Record<V,P::State>|source_row::<V,F,P::State,R>(r);
        let entries=exported::<X,V,C>(xs,ds);
        &&& entries==pushforward(original,from)
        &&& expectation(entries,test)==expectation(original,|r:setup_population_application::Record<V,P::State>|test(from(r)))
    }),
{
    let orig=setup_population_application::records(xs,rs);
    let from=|r:setup_population_application::Record<V,P::State>|source_row::<V,F,P::State,R>(r);
    let entries=exported::<X,V,C>(xs,ds);
    assert forall|i:int|0<=i<xs.len() implies #[trigger]entries[i]==(from(orig[i].0),orig[i].1) by{
        assert(ds[i].encodes::<V,C>(seq::visible(&rs[i].record()),rs[i].row().start.0,R::handoff(rs[i].row().start.0)));
    }
    mapped(orig,from,test);
    assert(entries =~= pushforward(orig,from));
}

pub open spec fn orders(h:Seq<mc::PublicAttempt>)->pc::Orders decreases h.len(){
    if h.len()==0{Seq::empty()}else{orders(h.drop_last())+h.last().orders}
}
pub open spec fn packets(h:Seq<mc::PublicAttempt>)->Seq<pc::Published> decreases h.len(){
    if h.len()==0{Seq::empty()}else{packets(h.drop_last())+h.last().packets}
}
proof fn flatten(h:Seq<mc::Attempt>)
    ensures orders(mc::public(h))==mc::orders(h),packets(mc::public(h))==mc::packets(h),
        mc::open(h)==(h.len()>0 && mc::public(h).last().result==mc::ResultCode::Ready),
    decreases h.len(),
{
    if h.len()>0{
        assert(mc::public(h).drop_last() =~= mc::public(h.drop_last()));
        assert(mc::public(h).last()==mc::projection(h.last()));
        flatten(h.drop_last());
        match h.last().status{pc::Status::Ready(_)=>{},_=>{}}
    }
}
// This proof-only function takes the private initial seed as its own argument.
// The executable public record and its encoder contain no slot for it.
pub open spec fn reconstructed<V,P:PacketPort,C:LabelCodec<V>>(e:usize,c:usize,seed:packet_reduction::Seed<P::State>,
    d:&Document)->reached_driver::Row<V,P::State>{
    let attempts=d.visible().attempts;
    let (s,q)=unconditioned_packet::replay(query_driver::Snapshot::empty(e,c),Seq::empty(),reached_driver::commands(orders(attempts)));
    let g=pc::evolution(P::game(),seed,packets(attempts)).0;
    reached_driver::Row{start:(d.label::<V,C>(),s,g),prefix:q,ready:attempts.len()>0 && attempts.last().result==mc::ResultCode::Ready}
}
pub proof fn restore<V,F,P:PacketPort,R:Gate<V,F>,C:LabelCodec<V>>(r:&seq::Reached<V,P>,d:&Document,
    e:usize,c:usize,limit:nat)
    requires r.origin(e,c,limit),d.encodes::<V,C>(seq::visible(&r.record()),r.row().start.0,R::handoff(r.row().start.0)),
    ensures reconstructed::<V,P,C>(e,c,r.seed(),d)==r.row(),
        pc::evolution(P::game(),r.seed(),packets(d.visible().attempts))==(r.row().start.2,true),
{
    flatten(r.record().attempts@);
}
// For an existing Draw, it suffices to bind its entropy projection to the
// reconstruction. The public attempt history belongs to these same occurrences.
pub proof fn capture<V,F,P:PacketPort,R:Gate<V,F>,D:seq::Draw<V,F,P,R>,C:LabelCodec<V>>(
    xs:Law<D::Entropy>,rs:Seq<seq::Reached<V,P>>,ds:Seq<Document>,seeds:spec_fn(D::Entropy)->packet_reduction::Seed<P::State>)
    requires xs.len()==rs.len(),paired::<V,F,P,R,C>(rs,ds),
        forall|i:int|0<=i<xs.len() ==> (#[trigger]rs[i]).follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),R::config().e,R::config().c)
            && mc::sourced::<D::Authority>(rs[i].record().attempts@) && rs[i].seed()==seeds(xs[i].0),
        forall|i:int|0<=i<xs.len() ==> D::project(xs[i].0)==#[trigger]reconstructed::<V,P,C>(R::config().e,R::config().c,seeds(xs[i].0),&ds[i]),
    ensures setup_population_application::captures::<V,F,P,R,D>(xs,rs),
{
    assert forall|i:int|0<=i<xs.len() implies (#[trigger]rs[i]).row()==D::project(xs[i].0) by{
        assert(ds[i].encodes::<V,C>(seq::visible(&rs[i].record()),rs[i].row().start.0,R::handoff(rs[i].row().start.0)));
        restore::<V,F,P,R,C>(&rs[i],&ds[i],R::config().e,R::config().c,D::limit() as nat);
    }
}
}
}
