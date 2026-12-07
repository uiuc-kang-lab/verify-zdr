pub mod attempt_event_format{
use super::*;
use recorded_setup_export as rec;
use public_context as pc;
use multi_context as mc;
use sequential_driver as seq;
use packet_environment::{self as pe,arguments::{Value,Arguments}};
use query_driver::{Action,Address,Call,Command,Input};
use packet_reduction::{Builder,Reduction};
use causal_coin_tree::Tape;
use unconditioned_runtime::Gate;
use retained_fixture::Agent;
verus! {

// Raw buffers form balanced trees, so their construction, traversal and
// destruction need logarithmic call depth even for a maximum-size offer.
pub enum Term{Nil,Byte(u8),Word(u128),Hash([u8;32]),One(Box<Term>),Pair(Box<Term>,Box<Term>)}
pub open spec fn one(x:Term)->Term{Term::One(Box::new(x))}
pub open spec fn pair(x:Term,y:Term)->Term{Term::Pair(Box::new(x),Box::new(y))}
fn cons(x:Term)->(o:Term) ensures o==one(x),{Term::One(Box::new(x))}
fn join(x:Term,y:Term)->(o:Term) ensures o==pair(x,y),{Term::Pair(Box::new(x),Box::new(y))}
pub open spec fn quad(a:Term,b:Term,c:Term,d:Term)->Term{pair(pair(a,b),pair(c,d))}
fn four(a:Term,b:Term,c:Term,d:Term)->(o:Term) ensures o==quad(a,b,c,d),{join(join(a,b),join(c,d))}
pub open spec fn left(x:Term)->Term{match x{Term::Pair(l,_)=>*l,_=>Term::Nil}}
pub open spec fn right(x:Term)->Term{match x{Term::Pair(_,r)=>*r,_=>Term::Nil}}
pub open spec fn parts(x:Term)->(Term,Term,Term,Term){(left(left(x)),right(left(x)),left(right(x)),right(right(x)))}
pub open spec fn num(x:Term)->u128{match x{Term::Word(w)=>w,_=>0}}
pub open spec fn small(x:Term)->u8{match x{Term::Byte(w)=>w,_=>0}}
pub open spec fn hash(x:Term)->[u8;32]{match x{Term::Hash(h)=>h,_=>arbitrary()}}
pub open spec fn list<X>(xs:Seq<X>,f:spec_fn(X)->Term)->Term decreases xs.len(){
    if xs.len()==0{Term::Nil}else if xs.len()==1{one(f(xs[0]))}else{
        let k=(xs.len()/2) as int;
        pair(list(xs.take(k),f),list(xs.skip(k),f))
    }
}
pub open spec fn items(t:Term)->Seq<Term> decreases t{
    match t{Term::One(x)=>seq![*x],Term::Pair(l,r)=>items(*l)+items(*r),_=>Seq::empty()}
}
pub proof fn unpack_list<X>(xs:Seq<X>,f:spec_fn(X)->Term)
    ensures items(list(xs,f))==xs.map(|_:int,x:X|f(x)),decreases xs.len(),
{
    if xs.len()>=2{
        let k=(xs.len()/2) as int;
        unpack_list(xs.take(k),f);unpack_list(xs.skip(k),f);
        assert(xs.take(k).map(|_:int,x:X|f(x))+xs.skip(k).map(|_:int,x:X|f(x)) =~= xs.map(|_:int,x:X|f(x)));
    }else if xs.len()==1{ assert(xs.map(|_:int,x:X|f(x)) =~= seq![f(xs[0])]); }
    else{assert(xs.map(|_:int,x:X|f(x)) =~= Seq::<Term>::empty());}
}
pub trait Elem<X>{spec fn form(x:X)->Term;fn put(x:&X)->(r:Term) ensures r==Self::form(*x);}
fn group<X,T:Elem<X>>(xs:&[X])->(r:Term) ensures r==list(xs@,|x:X|T::form(x)),decreases xs.len(),{
    if xs.len()==0{Term::Nil}else if xs.len()==1{cons(T::put(&xs[0]))}else{
        let k=xs.len()/2;join(group::<X,T>(&xs[..k]),group::<X,T>(&xs[k..]))
    }
}
pub struct Oct;
impl Elem<u8> for Oct{
    open spec fn form(x:u8)->Term{Term::Byte(x)}
    fn put(x:&u8)->(r:Term){Term::Byte(*x)}
}
pub open spec fn blob(b:Bytes)->Term{list(b,|x:u8|Oct::form(x))}
pub open spec fn octets(t:Term)->Bytes{items(t).map(|_:int,x:Term|small(x))}
pub proof fn bytes_back(b:Bytes) ensures octets(blob(b))==b,{
    unpack_list(b,|x:u8|Oct::form(x));assert(octets(blob(b)) =~= b);
}
pub open spec fn four_words(w:[u128;4])->Term{quad(Term::Word(w[0]),Term::Word(w[1]),Term::Word(w[2]),Term::Word(w[3]))}
fn words(w:[u128;4])->(t:Term) ensures t==four_words(w),{four(Term::Word(w[0]),Term::Word(w[1]),Term::Word(w[2]),Term::Word(w[3]))}
pub open spec fn read_words(t:Term)->[u128;4]{let p=parts(t);[num(p.0),num(p.1),num(p.2),num(p.3)]}
pub open spec fn deployment(d:[[u8;32];4])->Term{quad(Term::Hash(d[0]),Term::Hash(d[1]),Term::Hash(d[2]),Term::Hash(d[3]))}
fn hashes(d:[[u8;32];4])->(t:Term) ensures t==deployment(d),{four(Term::Hash(d[0]),Term::Hash(d[1]),Term::Hash(d[2]),Term::Hash(d[3]))}
pub open spec fn read_deployment(t:Term)->[[u8;32];4]{let p=parts(t);[hash(p.0),hash(p.1),hash(p.2),hash(p.3)]}
pub open spec fn claim(c:pc::Claim)->Term{
    quad(pair(Term::Word(c.context as u128),Term::Hash(c.challenge)),pair(Term::Hash(c.key),deployment(c.deployment)),
        pair(Term::Word(c.request as u128),Term::Word(c.response as u128)),Term::Hash(c.binding))
}
fn encode_claim(c:pc::Claim)->(o:Term) ensures o==claim(c),{
    four(join(Term::Word(c.context as u128),Term::Hash(c.challenge)),join(Term::Hash(c.key),hashes(c.deployment)),
        join(Term::Word(c.request as u128),Term::Word(c.response as u128)),Term::Hash(c.binding))
}
pub open spec fn read_claim(t:Term)->pc::Claim{
    let p=parts(t);
    pc::Claim{context:num(left(p.0)) as usize,challenge:hash(right(p.0)),key:hash(left(p.1)),deployment:read_deployment(right(p.1)),
        request:num(left(p.2)) as u32,response:num(right(p.2)) as u32,binding:hash(p.3)}
}
pub open spec fn offered(o:Option<(pc::Claim,Bytes)>)->Term{
    match o{None=>Term::Nil,Some((c,b))=>pair(claim(c),blob(b))}
}
pub open spec fn read_offer(t:Term)->Option<(pc::Claim,Bytes)>{
    if t is Pair{Some((read_claim(left(t)),octets(right(t))))}else{None}
}
fn with_offer(o:&pc::Offered)->(t:Term) ensures t==offered(Some((o.claim,o.bytes@))),{
    join(encode_claim(o.claim),group::<u8,Oct>(&o.bytes))
}
pub open spec fn option(b:Option<Bytes>)->Term{match b{Some(x)=>one(blob(x)),None=>Term::Nil}}
pub open spec fn read_option(t:Term)->Option<Bytes>{match t{Term::One(x)=>Some(octets(*x)),_=>None}}
fn optional(b:&Option<Vec<u8>>)->(t:Term) ensures t==option(pe::bytes(*b)),{
    match b{Some(x)=>cons(group::<u8,Oct>(x)),None=>Term::Nil}
}
pub open spec fn args(v:Value)->Term{
    match v{Value::Unit=>Term::Nil,Value::Prologue(a,b,c)=>pair(Term::Byte(0),quad(blob(a),blob(b),blob(c),Term::Nil)),
        Value::Peer(k,b)=>pair(Term::Byte(1),pair(Term::Hash(k),blob(b))),
        Value::Send(b,q,n)=>pair(Term::Byte(2),quad(blob(b),Term::Byte(if q{1}else{0}),Term::Word(n as u128),Term::Nil)),
        Value::Receive(n,b)=>pair(Term::Byte(3),pair(Term::Word(n as u128),blob(b)))}
}
fn arguments(v:&Arguments)->(t:Term) ensures t==args(v.value()),{
    match v{Arguments::Unit=>Term::Nil,Arguments::Prologue(a,b,c)=>join(Term::Byte(0),four(group::<u8,Oct>(a),group::<u8,Oct>(b),group::<u8,Oct>(c),Term::Nil)),
        Arguments::Peer(k,b)=>join(Term::Byte(1),join(Term::Hash(*k),group::<u8,Oct>(b))),
        Arguments::Send(b,q,n)=>join(Term::Byte(2),four(group::<u8,Oct>(b),Term::Byte(if *q{1}else{0}),Term::Word(*n as u128),Term::Nil)),
        Arguments::Receive(n,b)=>join(Term::Byte(3),join(Term::Word(*n as u128),group::<u8,Oct>(b)))}
}
pub open spec fn read_args(t:Term)->Value{
    let y=right(t);let p=parts(y);
    if !(t is Pair){Value::Unit}else{match small(left(t)){
        0=>Value::Prologue(octets(p.0),octets(p.1),octets(p.2)),
        1=>Value::Peer(hash(left(y)),octets(right(y))),
        2=>Value::Send(octets(p.0),small(p.1)==1,num(p.2) as u64),
        _=>Value::Receive(num(left(y)) as u64,octets(right(y))) }}
}
proof fn args_back(v:Value) ensures read_args(args(v))==v,{
    match v{Value::Unit=>{},Value::Prologue(a,b,c)=>{bytes_back(a);bytes_back(b);bytes_back(c);},
        Value::Peer(_,b)|Value::Send(b,_,_)|Value::Receive(_,b)=>bytes_back(b)}
}
pub struct Ord;
impl Elem<(Command,Action)> for Ord {
    open spec fn form(x:(Command,Action))->Term{let t=rec::order_form(x);pair(four_words(t.0),four_words(t.1))}
    fn put(x:&(Command,Action))->(out:Term){let (a,b)=rec::event_order(*x);join(words(a),words(b))}
}
pub open spec fn read_order(t:Term)->(Command,Action){rec::order((read_words(left(t)),read_words(right(t))))}
proof fn order_back(x:(Command,Action)) ensures read_order(Ord::form(x))==x,{
    match x.0{Command::Ask(c,_)|Command::Feedback(c,_,_)=>match c{_=>{}},_=>{}}
    match x.1{Action::Forward(c)=>match c.channel{_=>{}},_=>{}}
}
pub open spec fn packet(x:pc::Published)->Term{
    let w=x.wire;let c=w.call;quad(four_words([rec::channel_tag(c.channel),c.context as u128,c.session as u128,0]),
        four_words(rec::address_form(w.address)),args(w.body),option(x.reply))
}
pub struct Pkt;
impl Elem<pc::Observation> for Pkt{
    open spec fn form(x:pc::Observation)->Term{packet(x.row())}
    fn put(x:&pc::Observation)->(t:Term){
        let c=rec::event_call(x.call);four(words([c[0],c[1],c[2],0]),words(rec::event_address(x.call)),arguments(&x.body),optional(&x.reply))
    }
}
pub open spec fn read_packet(t:Term)->pc::Published{
    let p=parts(t);let c=read_words(p.0);
    pc::Published{wire:pe::Wire{call:Call{channel:rec::channel(c[0]),context:c[1] as usize,session:c[2] as usize},
        address:rec::address(read_words(p.1)),body:read_args(p.2)},reply:read_option(p.3)}
}
proof fn packet_back(x:pc::Published) ensures read_packet(packet(x))==x,{
    args_back(x.wire.body);if let Some(b)=x.reply{bytes_back(b);}
    match x.wire.address{Address::Root=>{},Address::Context(_)=>{},Address::Session(_,_)=>{},Address::Message(_,_,_)=>{}}
}
proof fn packet_rows(xs:Seq<pc::Observation>)
    ensures list(xs,|x:pc::Observation|Pkt::form(x))==list(xs.map(|_:int,x:pc::Observation|x.row()),|x:pc::Published|packet(x)),
    decreases xs.len(),
{
    if xs.len()>=2{
        let k=(xs.len()/2) as int;
        assert(xs.take(k).map(|_:int,x:pc::Observation|x.row()) =~= xs.map(|_:int,x:pc::Observation|x.row()).take(k));
        assert(xs.skip(k).map(|_:int,x:pc::Observation|x.row()) =~= xs.map(|_:int,x:pc::Observation|x.row()).skip(k));
        packet_rows(xs.take(k));packet_rows(xs.skip(k));
    }
}
pub struct Event<const H:usize>{pub result:u8,pub body:Term}
pub open spec fn make<const H:usize>(a:mc::PublicAttempt)->Event<H>{
    let req=quad(blob(a.challenge),deployment(a.deployment),Term::Word(a.request as u128),Term::Word(a.response as u128));
    Event{result:rec::result_tag(a.result),body:quad(req,offered(a.offer),list(a.orders,|x:(Command,Action)|Ord::form(x)),list(a.packets,|x:pc::Published|packet(x)))}
}
pub open spec fn decode<const H:usize>(event:Event<H>)->mc::PublicAttempt{
    let p=parts(event.body);let r=parts(p.0);
    mc::PublicAttempt{challenge:octets(r.0),deployment:read_deployment(r.1),request:num(r.2) as u32,response:num(r.3) as u32,
        result:rec::result(event.result),offer:read_offer(p.1),orders:items(p.2).map(|_:int,t:Term|read_order(t)),
        packets:items(p.3).map(|_:int,t:Term|read_packet(t))}
}
proof fn deployment_back(d:[[u8;32];4]) ensures read_deployment(deployment(d))==d,{
    let w=read_deployment(deployment(d));
    assert(w[0]==d[0] && w[1]==d[1] && w[2]==d[2] && w[3]==d[3]);
    assert(w =~= d);
}
proof fn claim_back(c:pc::Claim) ensures read_claim(claim(c))==c,{deployment_back(c.deployment);}
pub proof fn roundtrip<const H:usize>(a:mc::PublicAttempt) ensures decode(make::<H>(a))==a,{
    bytes_back(a.challenge);deployment_back(a.deployment);
    if let Some((c,b))=a.offer{bytes_back(b);claim_back(c);}
    assert(read_offer(offered(a.offer))==a.offer);
    assert(rec::result(rec::result_tag(a.result))==a.result);
    unpack_list(a.orders,|x:(Command,Action)|Ord::form(x));unpack_list(a.packets,|x:pc::Published|packet(x));
    let b=decode(make::<H>(a));
    assert(b.orders =~= a.orders) by{
        assert forall|i:int|0<=i<a.orders.len() implies #[trigger]b.orders[i]==a.orders[i] by{order_back(a.orders[i]);}
    }
    assert(b.packets =~= a.packets) by{
        assert forall|i:int|0<=i<a.packets.len() implies #[trigger]b.packets[i]==a.packets[i] by{packet_back(a.packets[i]);}
    }
}
fn observed_status(st:&pc::Status)->(out:(u8,Term))
    ensures out.0==rec::result_tag(mc::code(st)),out.1==offered(match st.offered(){Some(o)=>Some((o.claim,o.bytes@)),None=>None}),{
    match st{
        pc::Status::InvalidLimits=>(0,Term::Nil),pc::Status::ConfigurationMismatch=>(1,Term::Nil),pc::Status::MalformedChallenge=>(2,Term::Nil),
        pc::Status::StartRefused=>(3,Term::Nil),pc::Status::StartSilent=>(4,Term::Nil),pc::Status::StartFeedback=>(5,Term::Nil),
        pc::Status::EpochRefused=>(6,Term::Nil),pc::Status::ContextRefused=>(7,Term::Nil),pc::Status::ContextSilent=>(8,Term::Nil),
        pc::Status::MalformedKey=>(9,Term::Nil),pc::Status::ContextFeedback=>(10,Term::Nil),pc::Status::Denied=>(11,Term::Nil),
        pc::Status::IssueFailed=>(12,Term::Nil),pc::Status::BadEvidence=>(13,Term::Nil),pc::Status::PrologueRefused(o)=>(14,with_offer(o)),
        pc::Status::PrologueSilent(o)=>(15,with_offer(o)),pc::Status::MalformedReady(o)=>(16,with_offer(o)),
        pc::Status::PrologueFeedback(o)=>(17,with_offer(o)),pc::Status::Ready(o)=>(18,with_offer(o))}
}
fn event<const H:usize>(a:&mc::Attempt)->(e:Event<H>) ensures e==make::<H>(mc::projection(*a)),{
    let r=&a.request;
    let req=four(group::<u8,Oct>(&r.challenge),hashes(r.deployment),Term::Word(r.request as u128),Term::Word(r.response as u128));
    let (result,offer)=observed_status(&a.status);
    let os=group::<(Command,Action),Ord>(&a.history.events);let ps=group::<pc::Observation,Pkt>(&a.history.packets);
    proof{packet_rows(a.history.packets@);
        assert(a.history.packets@.map(|_:int,x:pc::Observation|x.row()) =~= a.history.rows());
        assert(ps==list(a.history.rows(),|x:pc::Published|packet(x)));}
    Event{result,body:four(req,offer,os,ps)}
}
pub open spec fn wire(t:Term)->Bytes decreases t{
    match t{
        Term::Nil=>seq![0u8],Term::Byte(x)=>seq![1u8,x],Term::Word(x)=>seq![2u8]+vstd::bytes::spec_u128_to_le_bytes(x),
        Term::Hash(h)=>seq![3u8]+h@,Term::One(x)=>seq![4u8]+wire(*x),Term::Pair(x,y)=>seq![5u8]+wire(*x)+wire(*y)
    }
}
fn write(t:&Term,out:&mut Vec<u8>) ensures final(out)@==old(out)@+wire(*t),decreases t,{
    let ghost before=out@;
    match t{
        Term::Nil=>out.push(0),Term::Byte(x)=>{out.push(1);out.push(*x);},
        Term::Word(x)=>{out.push(2);let b=vstd::bytes::u128_to_le_bytes(*x);out.extend_from_slice(&b);},
        Term::Hash(h)=>{out.push(3);out.extend_from_slice(h);},Term::One(x)=>{out.push(4);write(x,out);},
        Term::Pair(x,y)=>{out.push(5);write(x,out);write(y,out);}
    }
    assert(out@ =~= before+wire(*t));
}
proof fn tag(t:Term) ensures wire(t).len()>0,wire(t)[0]==match t{Term::Nil=>0u8,Term::Byte(_)=>1,Term::Word(_)=>2,
    Term::Hash(_)=>3,Term::One(_)=>4,Term::Pair(_,_)=>5}, {match t{_=>{}}}
proof fn front(prefix:Bytes,suffix:Bytes) ensures (prefix+suffix).take(prefix.len() as int)==prefix,
    (prefix+suffix).skip(prefix.len() as int)==suffix,{
    assert((prefix+suffix).take(prefix.len() as int) =~= prefix);assert((prefix+suffix).skip(prefix.len() as int) =~= suffix);
}
proof fn separate(a:Bytes,b:Bytes,x:Bytes,y:Bytes)
    requires a.len()==b.len(),a+x==b+y,ensures a==b,x==y,{front(a,x);front(b,y);}
pub proof fn prefix_free(a:Term,b:Term,x:Bytes,y:Bytes)
    requires wire(a)+x==wire(b)+y,ensures a==b,x==y,decreases a,{
    tag(a);tag(b);
    assert((wire(a)+x)[0]==wire(a)[0]);assert((wire(b)+y)[0]==wire(b)[0]);
    assert(wire(a)[0]==wire(b)[0]);
    match (a,b){
        (Term::Nil,Term::Nil)|(Term::Byte(_),Term::Byte(_))|(Term::Hash(_),Term::Hash(_))=>{
            separate(wire(a),wire(b),x,y);
            if let (Term::Hash(h),Term::Hash(j))=(a,b){front(seq![3u8],h@);front(seq![3u8],j@);assert(h =~= j);}
        },
        (Term::Word(n),Term::Word(m))=>{
            vstd::bytes::lemma_auto_spec_u128_to_from_le_bytes();
            separate(wire(a),wire(b),x,y);
            front(seq![2u8],vstd::bytes::spec_u128_to_le_bytes(n));front(seq![2u8],vstd::bytes::spec_u128_to_le_bytes(m));
        },
        (Term::One(l),Term::One(r))=>{
            assert(wire(a)+x =~= seq![4u8]+(wire(*l)+x));assert(wire(b)+y =~= seq![4u8]+(wire(*r)+y));
            separate(seq![4u8],seq![4u8],wire(*l)+x,wire(*r)+y);prefix_free(*l,*r,x,y);
        },
        (Term::Pair(u,v),Term::Pair(s,t))=>{
            assert(wire(a)+x =~= seq![5u8]+(wire(*u)+(wire(*v)+x)));assert(wire(b)+y =~= seq![5u8]+(wire(*s)+(wire(*t)+y)));
            separate(seq![5u8],seq![5u8],wire(*u)+(wire(*v)+x),wire(*s)+(wire(*t)+y));
            prefix_free(*u,*s,wire(*v)+x,wire(*t)+y);prefix_free(*v,*t,x,y);
        },_=>{}
    }
}
pub struct Codec;
impl<const H:usize> rec::LabelCodec<Event<H>> for Codec{
    open spec fn bytes(e:Event<H>)->Bytes{seq![e.result]+wire(e.body)}
    open spec fn item(b:Bytes)->Option<Event<H>>{
        let valid=|e:Event<H>|seq![e.result]+wire(e.body)==b;
        if exists|e:Event<H>|#[trigger]valid(e){Some(choose|e:Event<H>|#[trigger]valid(e))}else{None}
    }
    fn encode(e:&Event<H>)->(out:Vec<u8>){
        let mut out=Vec::new();out.push(e.result);write(&e.body,&mut out);
        proof{
            let valid=|x:Event<H>|seq![x.result]+wire(x.body)==out@;
            assert(valid(*e));let x=choose|x:Event<H>|#[trigger]valid(x);
            separate(seq![e.result],seq![x.result],wire(e.body),wire(x.body));
            assert(wire(e.body)+Seq::empty() =~= wire(x.body)+Seq::empty());
            prefix_free(e.body,x.body,Seq::empty(),Seq::empty());
            assert(seq![e.result][0]==e.result);assert(seq![x.result][0]==x.result);assert(x==*e);
        }
        out
    }
}

pub open spec fn events<const H:usize>(t:seq::PublicHistory)->Seq<Event<H>>{
    t.attempts.map(|_:int,a:mc::PublicAttempt|make::<H>(a))
}
pub open spec fn reason<const H:usize>(h:Seq<Event<H>>)->mc::End{
    if h.len()>0 && h.last().result!=18{mc::End::Terminal}else if h.len()==H{mc::End::Limit}else{mc::End::Policy}
}
pub open spec fn go<const H:usize>(h:Seq<Event<H>>)->bool{h.len()>0 && h.len()==H && h.last().result==18}
pub open spec fn stopped<const H:usize>(h:Seq<Event<H>>)->bool{h.len()>0 && h.last().result!=18}
fn gate<const H:usize>(h:&[Event<H>])->(v:bool) ensures v==go(h@),{
    h.len()>0 && h.len()==H && h[h.len()-1].result==18
}
pub struct Format;
impl<const H:usize> Builder<Seq<Event<H>>,u8> for Agent{
    type Local=[Event<H>];
    open spec fn seed(h:&[Event<H>])->Seq<Event<H>>{h@}
    open spec fn config()->Reduction<Seq<Event<H>>,(nat,bool),(),(),(nat,bool),u8>{
        let d=<Agent as Builder<bool,u8>>::config();
        Reduction{initial:|h:Seq<Event<H>>|(d.initial)(go(h)),observer:|h:Seq<Event<H>>|(d.observer)(go(h)),
            draw:|h:Seq<Event<H>>,i:int,t:Tape|(d.draw)(go(h),i,t),plan:d.plan,publish:d.publish,e:3,c:1}
    }
    fn start(h:&[Event<H>])->(r:Self){<Agent as Builder<bool,u8>>::start(&gate(h))}
    fn word(h:&[Event<H>],i:usize,b:&[bool])->(k:u64){<Agent as Builder<bool,u8>>::word(&gate(h),i,b)}
}
impl<const H:usize> Gate<Event<H>,u8> for Agent{
    open spec fn handoff(h:Seq<Event<H>>)->bool{go(h)}
    open spec fn stopped(h:Seq<Event<H>>)->bool{stopped(h)}
    proof fn public_input(_h:&[Event<H>]){}
    fn open(h:&[Event<H>])->(r:bool){gate(h)}
    fn final_prefix(h:&[Event<H>])->(r:bool){h.len()>0 && h[h.len()-1].result!=18}
}
impl<const H:usize> seq::Label<Event<H>,u8,Agent> for Format{
    open spec fn label(t:seq::PublicHistory)->Seq<Event<H>>{events(t)}
    fn public(t:&mc::Transcript)->(out:Vec<Event<H>>){
        let mut out=Vec::new();
        for i in 0..t.attempts.len()
            invariant out.len()==i,forall|j:int|0<=j<i ==> (#[trigger]out@[j])==make::<H>(mc::projection(t.attempts@[j])),
        {out.push(event::<H>(&t.attempts[i]));}
        assert(out@ =~= events(seq::visible(t)));
        if out.len()>0{
            assert(out@.last()==make::<H>(mc::projection(t.attempts@.last())));
            proof{match t.attempts@.last().status{pc::Status::Ready(_)=>{},_=>{}}}
        }
        out
    }
}
pub proof fn prefix<const H:usize>(a:seq::PublicHistory,b:seq::PublicHistory,k:int)
    requires 0<=k<=a.attempts.len(),k<=b.attempts.len(),a.attempts.take(k)==b.attempts.take(k),
    ensures events::<H>(a).take(k)==events::<H>(b).take(k),events::<H>(a).len()==a.attempts.len(),
        events::<H>(a).map(|_:int,e:Event<H>|decode(e))==a.attempts,{
    assert(events::<H>(a).take(k) =~= events::<H>(b).take(k)) by{
        assert forall|i:int|0<=i<k implies events::<H>(a)[i]==#[trigger]events::<H>(b)[i] by{
            assert(a.attempts.take(k)[i]==a.attempts[i]);assert(b.attempts.take(k)[i]==b.attempts[i]);
            assert(events::<H>(a)[i]==make::<H>(a.attempts[i]));assert(events::<H>(b)[i]==make::<H>(b.attempts[i]));}
    }
    assert(events::<H>(a).map(|_:int,e:Event<H>|decode(e)) =~= a.attempts) by{
        assert forall|i:int|0<=i<a.attempts.len() implies decode(#[trigger]events::<H>(a)[i])==a.attempts[i] by{roundtrip::<H>(a.attempts[i]);}
    }
}
pub proof fn terminal<const H:usize,K:mc::Policy>(k:&K,t:&mc::Transcript)
    requires mc::policy_path(k,t,H as nat),
    ensures ({let h=events::<H>(seq::visible(t));&&& reason(h)==t.end &&& stopped(h)==(t.end==mc::End::Terminal)
        &&& go(h)==(t.end==mc::End::Limit && mc::open(t.attempts@))}),
{
    let h=events::<H>(seq::visible(t));
    if t.attempts.len()>0{
        assert(h.last()==make::<H>(mc::projection(t.attempts@.last())));
        match t.attempts@.last().status{pc::Status::Ready(_)=>{},_=>{}}
        if mc::all_ready(t.attempts@){assert(t.attempts@[t.attempts.len() as int-1].status is Ready);}
    }
}pub open spec fn aligned<const H:usize>(d:&rec::Document)->bool{
    let v=d.visible();let h=d.label::<Event<H>,Codec>();
    &&& events::<H>(v)==h && h.len()==v.attempts.len() && d.history.len()==h.len()
    &&& h.map(|_:int,e:Event<H>|decode(e))==v.attempts
    &&& reason(h)==v.end && d.handoff==go(h) && stopped(h)==(v.end==mc::End::Terminal)
}
pub proof fn document<const H:usize,P:pe::PacketPort,K:mc::Policy>(r:&seq::Reached<Event<H>,P>,d:&rec::Document,k:&K,e:usize,c:usize)
    requires r.follows::<u8,Agent,K,Format>(k,H,e,c),
        d.encodes::<Event<H>,Codec>(seq::visible(&r.record()),r.row().start.0,go(r.row().start.0)),
    ensures aligned::<H>(d),r.row().start.0==events(d.visible()),
{
    terminal::<H,K>(k,&r.record());prefix::<H>(d.visible(),d.visible(),0);
}
// Both wrappers bind the public gate horizon to the actual setup loop limit.
pub fn acquire<const H:usize,P:pe::PacketPort,I:pc::Issuer,K:mc::Policy>(e:usize,c:usize,k:&K,
    issuer:&mut I,book:&mut pc::Challenges,port:P,words:Vec<u64>)->(out:(seq::Reached<Event<H>,P>,rec::Document))
    requires port.invocations().len()==0,words.len()>=mc::reserve(H as nat),
    ensures out.0.follows::<u8,Agent,K,Format>(k,H,e,c),mc::sourced::<I>(out.0.record().attempts@),
        out.1.encodes::<Event<H>,Codec>(seq::visible(&out.0.record()),out.0.row().start.0,go(out.0.row().start.0)),
        aligned::<H>(&out.1),out.0.seed()==(packet_reduction::Seed{inner:port.state(),words:words@}),
{
    let out=rec::acquire::<Event<H>,u8,P,I,Agent,K,Format,Codec>(e,c,k,H,issuer,book,port,words);
    proof{document::<H,P,K>(&out.0,&out.1,k,e,c);}
    out
}
pub fn collect<const H:usize,P:pe::PacketPort,I:pc::Issuer,K:mc::Policy>(tickets:Vec<rec::Ticket<I,P>>,k:&K,e:usize,c:usize)
    ->(out:rec::Batch<Event<H>,P>)
    requires forall|i:int|0<=i<tickets.len() ==> rec::usable(#[trigger]tickets@[i],H),
    ensures out.reached.len()==tickets.len(),rec::paired::<Event<H>,u8,P,Agent,Codec>(out.reached@,out.documents@),
        forall|i:int|0<=i<tickets.len() ==> aligned::<H>(#[trigger]&out.documents@[i])
            && out.reached@[i].follows::<u8,Agent,K,Format>(k,H,e,c) && mc::sourced::<I>(out.reached@[i].record().attempts@)
            && out.reached@[i].seed()==(packet_reduction::Seed{inner:tickets@[i].port.state(),words:tickets@[i].words@}),
{
    let out=rec::collect::<Event<H>,u8,P,I,Agent,K,Format,Codec>(tickets,k,H,e,c);
    assert forall|i:int|0<=i<tickets.len() implies aligned::<H>(#[trigger]&out.documents@[i]) by{
        assert(out.reached@[i].follows::<u8,Agent,K,Format>(k,H,e,c));
        document::<H,P,K>(&out.reached@[i],&out.documents@[i],k,e,c);
    }
    out
}
}
}
