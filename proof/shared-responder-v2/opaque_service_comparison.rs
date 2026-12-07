//! Compare an opaque middle-game split with the one service worker which produced it.
use crate::opaque_record_service::{RawPacket,RawService};
use confined_boundary::{composition::{self,Failure,Handler,Transport},effects::{self,Error,Io,Call,Calls,measured_prelude::owned},
    noise_nk as nk,offer,records,server,Completion};
use vstd::prelude::*;

verus! {
pub struct Trace {
    pub read:Option<Result<usize,Error>>,pub input:Seq<u8>,pub request:Option<Seq<u8>>,pub plain:Option<Seq<u8>>,
    pub attempt:Option<(Seq<u8>,Seq<u8>)>,pub after:Seq<(Seq<u8>,Seq<u8>,Completion)>,pub prefix:Seq<u8>,
    pub writes:Calls,pub result:Result<(),Error>,pub receipt:Option<(usize,[u8;32])>,pub cost:(nat,nat),
}
pub open spec fn receipt<'r>(v:Result<owned::ServiceReceipt<'r>,Error>)->Option<(usize,[u8;32])>{
    match v{Ok(w)=>Some((w.address(),w.expected())),_=>None}
}
pub open spec fn middle<K:nk::Primitives,H:Handler>(r:owned::RecordStreamReport<'static,RawPacket<K>,H>)->Trace{
    Trace{read:r.read_result(),input:r.received(),request:r.request_wire(),plain:r.request_plain(),attempt:r.response_attempt(),
        after:r.after().calls(),prefix:r.sent(),writes:r.write_calls(),result:r.write_result(),receipt:receipt(r.returned()),cost:r.operations()}
}
pub open spec fn measured<'r,K:nk::Primitives,H:Handler>(r:owned::ServiceStreamReport<'r,K,H>)->Trace{
    Trace{read:r.read_result(),input:r.received(),request:r.request_wire(),plain:r.request_plain(),attempt:r.response_attempt(),
        after:r.after().calls(),prefix:r.sent(),writes:r.write_calls(),result:r.write_result(),receipt:receipt(r.returned()),cost:r.operations()}
}
pub open spec fn admitted<K:nk::Primitives>(recv:Seq<u8>,cap:u32,w:Seq<u8>)->Option<Seq<u8>>{
    let p=K::open_model(recv,0,Seq::empty(),w);
    if 25<=w.len()<=cap+25 && p.is_some() && records::request_valid(p.unwrap(),cap as usize){p}else{None}
}
pub open spec fn normal<K:nk::Primitives,S:server::Primitives>(t:Trace,recv:Seq<u8>,send:Seq<u8>,ctx:usize,address:usize,q:u32,r:u32)->bool{
    &&& t.writes.len()>=2 ==> t.prefix.len()>=4
    &&& t.read.is_some()==(ctx==address && q<=61440 && r<=61440)
    &&& t.read matches Some(result) ==> exists|buffer:Seq<u8>| buffer.len()==61466 && effects::frame_read(result,t.input,buffer,61466)
    &&& t.request.is_some()==(t.read matches Some(Ok(_)))
    &&& t.request matches Some(w) ==> t.input==effects::frame(w)
    &&& t.plain==match t.request{Some(w)=>admitted::<K>(recv,q,w),None=>None}
    &&& t.cost==(if t.request matches Some(w) && 25<=w.len()<=q+25{1nat}else{0nat},if t.plain.is_some(){1nat}else{0nat})
    &&& t.attempt.is_some()==t.plain.is_some()
    &&& t.attempt matches Some((c,p)) ==> ({
        &&& t.after.len()>0 && t.after.last().0==t.plain.unwrap().skip(9) && composition::response_for(t.plain.unwrap(),t.after.last().1,t.after.last().2,p,r as usize)
        &&& c==K::seal_model(send,0,Seq::empty(),p)
        &&& effects::writes(c,t.prefix,61466,t.result,t.writes) && 26<=c.len()<=61466 && t.prefix.is_prefix_of(effects::frame(c))
    })
    &&& t.attempt.is_none() ==> t.prefix.len()==0 && t.writes.len()==0 && t.result.is_err()
    &&& t.read.is_none() ==> t.result==Err(Error::Protocol) && t.input.len()==0
    &&& t.read matches Some(Err(e)) ==> t.result==Err(e)
    &&& t.request matches Some(w) ==> ({
        let p=K::open_model(recv,0,Seq::empty(),w);
        &&& t.cost.0==0 ==> t.result==Err(Error::Protocol)
        &&& t.cost.0==1 && p.is_none() ==> t.result==Err(Error::Channel(Failure::Crypto))
        &&& t.cost.0==1 && p.is_some() && t.plain.is_none() ==> t.result==Err(Error::Channel(Failure::Protocol))
    })
    &&& t.receipt==if t.result.is_ok(){Some((ctx,S::digest(t.attempt.unwrap().0)))}else{None}
}

/// The host fixes only each write's transferred byte count and return, or the flush return.
pub open spec fn disposition(op:Call)->(int,bool){
    match op{Call::Write(_,prefix,ok)=>(prefix.len() as int,ok),Call::Flush(ok)=>(-1,ok),Call::Read(_,_,ok)=>(-2,ok)}
}
pub open spec fn same_returns(a:Calls,b:Calls)->bool{
    a.len()==b.len() && forall|i:int| 0<=i<a.len() ==> #[trigger] disposition(a[i])==disposition(b[i])
}
pub open spec fn same_handler_choice(a:Trace,b:Trace)->bool{
    a.plain.is_some() ==> a.after.last().1==b.after.last().1 && a.after.last().2==b.after.last().2
}
pub open spec fn deterministic_choices<H:Handler,J:Handler>(left:H,right:J,body:Seq<u8>)->bool {
    forall|x:Seq<u8>,s:Completion,y:Seq<u8>,t:Completion|
        #[trigger] left.allowed(body,x,s) && #[trigger] right.allowed(body,y,t) ==> x==y && s==t
}
pub open spec fn comparison(a:Trace,b:Trace)->bool{
    a.input==b.input ==> ({
        &&& a.read==b.read && a.request==b.request && a.plain==b.plain && a.cost==b.cost
        &&& a.attempt.is_some()==b.attempt.is_some()
        &&& a.plain.is_some() ==> a.after.last().0==b.after.last().0 && a.after.last().0==a.plain.unwrap().skip(9)
        &&& a.attempt.is_none() ==> a.result==b.result && a.writes==b.writes && a.prefix==b.prefix && a.receipt==b.receipt
        &&& same_handler_choice(a,b) ==> ({
            &&& a.attempt==b.attempt
            &&& same_returns(a.writes,b.writes) ==> a.writes==b.writes && a.prefix==b.prefix && a.result==b.result && a.receipt==b.receipt
        })
    })
}
proof fn read_result(wire:Seq<u8>,buf:Seq<u8>,v:Result<usize,Error>)
    requires buf.len()==61466,effects::frame_read(v,wire,buf,61466),
    ensures v==if wire.len()<4 {Err(Error::Io)}else{
        let n=offer::word(wire,0);
        if n==0 || n>61466{Err(Error::Protocol)}else if wire.len()==4+n{Ok(n as usize)}else{Err(Error::Io)}
    },
{
    if let Ok(n)=v{
        let x=n as u32;
        assert(((x>>24) as u8) as u32*16777216+((x>>16) as u8) as u32*65536+((x>>8) as u8) as u32*256+(x as u8) as u32==x) by(bit_vector);
        assert(wire.take(4) =~= offer::word_bytes(x));
        assert(offer::word(wire,0)==offer::word(offer::word_bytes(x),0));
    }
}
proof fn selected_response(request:Seq<u8>,out:Seq<u8>,code:Completion,cap:usize,a:Seq<u8>,b:Seq<u8>)
    requires request.len()>=9,composition::response_for(request,out,code,a,cap),composition::response_for(request,out,code,b,cap),
    ensures a==b,
{
    match code{Completion::Complete(_)=>{},Completion::Rejected=>{},Completion::Failed=>{},Completion::Cancelled=>{}}
    assert(a.skip(10) =~= b.skip(10));
    assert forall|j:int| 0<=j<8 implies #[trigger] a[j+1]==b[j+1] by {
        assert(a[j+1]==request.subrange(1,9)[j]);
        assert(b[j+1]==request.subrange(1,9)[j]);
    }
    assert(a.subrange(1,9) =~= b.subrange(1,9));
    assert forall|i:int| 0<=i<a.len() implies a[i]==b[i] by {
        if 1<=i<=8{assert(a.subrange(1,9)[i-1]==a[i]);assert(b.subrange(1,9)[i-1]==b[i]);}
        if i>=10{assert(a.skip(10)[i-10]==a[i]);assert(b.skip(10)[i-10]==b[i]);}
    }
    assert(a =~= b);
}
proof fn write_result(a:Trace,b:Trace,c:Seq<u8>)
    requires a.writes.len()>=2 ==> a.prefix.len()>=4,b.writes.len()>=2 ==> b.prefix.len()>=4,
        26<=c.len()<=61466,effects::writes(c,a.prefix,61466,a.result,a.writes),
        effects::writes(c,b.prefix,61466,b.result,b.writes),a.prefix.is_prefix_of(effects::frame(c)),b.prefix.is_prefix_of(effects::frame(c)),same_returns(a.writes,b.writes),
    ensures a.writes==b.writes && a.prefix==b.prefix && a.result==b.result,
{
    assert(disposition(a.writes[0])==disposition(b.writes[0]));
    if a.writes.len()>=2{assert(disposition(a.writes[1])==disposition(b.writes[1]));}
    if a.writes.len()==3{
        assert(disposition(a.writes[2])==disposition(b.writes[2]));
        assert(a.result==b.result);
    }else if a.writes.len()==2{
        assert(a.prefix.len()>=4 && b.prefix.len()>=4);
        assert(a.prefix.skip(4).len()==b.prefix.skip(4).len());
    }
    assert(a.prefix.len()==b.prefix.len());
    assert(a.prefix =~= b.prefix);
    assert(a.writes =~= b.writes);
}
pub proof fn compare_traces<K:nk::Primitives,S:server::Primitives>(a:Trace,b:Trace,rx:Seq<u8>,tx:Seq<u8>,ctx:usize,address:usize,q:u32,r:u32)
    requires normal::<K,S>(a,rx,tx,ctx,address,q,r),normal::<K,S>(b,rx,tx,ctx,address,q,r),
    ensures comparison(a,b),
{
    if a.input!=b.input{return;}
    if let Some(ra)=a.read{
        let rb=b.read.unwrap();
        let ba=choose|v:Seq<u8>|v.len()==61466 && effects::frame_read(ra,a.input,v,61466);
        let bb=choose|v:Seq<u8>|v.len()==61466 && effects::frame_read(rb,b.input,v,61466);
        read_result(a.input,ba,ra);read_result(b.input,bb,rb);
    }
    if let Some(w)=a.request{
        assert(a.input.skip(4) =~= w);
        assert(b.input.skip(4) =~= b.request.unwrap());
    }
    assert(a.read==b.read && a.request==b.request && a.plain==b.plain && a.cost==b.cost);
    assert(a.attempt.is_some()==b.attempt.is_some());
    if a.attempt.is_none(){
        if let Some(w)=a.request{
            let p=K::open_model(rx,0,Seq::empty(),w);
            if a.cost.0==0{}else if let Some(_)=p{}else{}
        }else if a.read.is_some(){assert(a.read.unwrap().is_err());}
        assert(a.result==b.result);
        assert(a.prefix =~= b.prefix);
        assert(a.writes =~= b.writes);
    }
    if a.attempt.is_some() && same_handler_choice(a,b){
        let (c,p)=a.attempt.unwrap();let (d,f)=b.attempt.unwrap();
        selected_response(a.plain.unwrap(),a.after.last().1,a.after.last().2,r as usize,p,f);
        assert(c==d && p==f);
        if same_returns(a.writes,b.writes){write_result(a,b,c);assert(a.receipt==b.receipt);}
    }
}

/// The returned digest is tested on each independently delivered receipt stream.
pub fn accept<'a,'b,I:Io,J:Io>(left:owned::ServiceReceipt<'a>,right:owned::ServiceReceipt<'b>,ctx:usize,x:&mut I,y:&mut J)
    ->(out:(Result<(),Error>,Result<(),Error>))
    requires left.address()==right.address(),left.expected()==right.expected(),
    ensures final(x).observed()==old(x).observed() && final(y).observed()==old(y).observed(),
        (final(x).received().skip(old(x).received().len() as int)==final(y).received().skip(old(y).received().len() as int))
            ==> out.0.is_ok()==out.1.is_ok(),
        ctx!=left.address() ==> out==(Err(Error::Protocol),Err(Error::Protocol)) && *final(x)==*old(x) && *final(y)==*old(y),
{
    let a=left.accept(ctx,x);let b=right.accept(ctx,y);
    proof {
        if ctx==left.address(){
            let frame=effects::frame(left.expected()@);
            if old(x).received().is_prefix_of(x.received()){assert(x.received() =~= old(x).received()+x.received().skip(old(x).received().len() as int));}
            if old(y).received().is_prefix_of(y.received()){assert(y.received() =~= old(y).received()+y.received().skip(old(y).received().len() as int));}
            if a.is_ok(){assert(x.received().skip(old(x).received().len() as int) =~= frame);}
            if b.is_ok(){assert(y.received().skip(old(y).received().len() as int) =~= frame);}
        }
    }
    (a,b)
}

/// Execute each physical endpoint separately; the comparison inputs are the selected addresses, private directions and bound caps.
pub fn compare<'r,K:nk::Primitives,S:server::Primitives<Handshake=nk::Handshake<K>>,H:Handler,J:Handler,I:Io,U:Io>(
    local:RawService<K,H>,cert:owned::SourceCompleted<'r,S,K,J>,ctx:usize,local_io:&mut I,service_io:&mut U)
    ->(o:(owned::RecordStreamReport<'static,RawPacket<K>,H>,owned::ServiceStreamReport<'r,K,J>))
    requires local.actor().producer().ready(),cert.worker().producer().ready(),
        owned::source_record::<S,K,J>(cert.original(),cert.worker(),cert.first(),cert.second()),
        local.context()==cert.address().0 && local.actor().limits()==cert.worker().limits(),
        local.receive()==cert.worker().channel().receive_key() && local.send()==cert.worker().channel().send_key(),
    ensures comparison(middle(o.0),measured(o.1)),
        normal::<K,S>(middle(o.0),local.receive(),local.send(),ctx,local.context(),cert.worker().limits().0,cert.worker().limits().1),
        normal::<K,S>(measured(o.1),local.receive(),local.send(),ctx,local.context(),cert.worker().limits().0,cert.worker().limits().1),
        ({let a=middle(o.0);let b=measured(o.1);
            a.input==b.input && a.plain.is_some() && deterministic_choices(local.actor().producer(),cert.worker().producer(),a.plain.unwrap().skip(9))
                ==> same_handler_choice(a,b)
        }),
        final(local_io).observed()==old(local_io).observed()+middle(o.0).prefix,
        final(service_io).observed()==old(service_io).observed()+measured(o.1).prefix,
        final(local_io).received()==old(local_io).received()+middle(o.0).input,
        final(service_io).received()==old(service_io).received()+measured(o.1).input,
{
    let a=local.serve::<S,I>(ctx,local_io);
    let b=cert.serve_stream(ctx,service_io);
    proof {
        let w=cert.worker();let c=w.channel();let m=middle(a);let g=measured(b);
        let qa=w.limits().0;let ra=w.limits().1;
        c.packet_operations(g.request.unwrap(),g.plain.unwrap());
        c.packet_operations(g.attempt.unwrap().0,g.attempt.unwrap().1);
        if let Some((wire,plain))=m.attempt{
            let handler=a.after();
            let (output,code)=choose|output:Seq<u8>,code:Completion|
                handler.calls()==local.actor().producer().calls().push((m.plain.unwrap().skip(9),output,code))
                && local.actor().producer().allowed(m.plain.unwrap().skip(9),output,code)
                && composition::response_for(m.plain.unwrap(),output,code,plain,ra as usize);
        }
        if let Some((wire,plain))=g.attempt{
            let (output,code)=choose|output:Seq<u8>,code:Completion|
                b.after().calls()==w.producer().calls().push((g.plain.unwrap().skip(9),output,code))
                && w.producer().allowed(g.plain.unwrap().skip(9),output,code)
                && composition::response_for(g.plain.unwrap(),output,code,plain,ra as usize);
        }
        assert(normal::<K,S>(m,local.receive(),local.send(),ctx,local.context(),qa,ra));
        assert(normal::<K,S>(g,local.receive(),local.send(),ctx,local.context(),qa,ra));
        compare_traces::<K,S>(m,g,local.receive(),local.send(),ctx,local.context(),qa,ra);
        if m.input==g.input && m.plain.is_some() {
            let body=m.plain.unwrap().skip(9);
            assert(local.actor().producer().allowed(body,m.after.last().1,m.after.last().2));
            assert(w.producer().allowed(body,g.after.last().1,g.after.last().2));
        }
    }
    (a,b)
}
}
