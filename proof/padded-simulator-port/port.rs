//! Public command and response types for the complete padded socket schedule.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{activation::Buffer,application as a,dispatch,flights::Flight,forward::PublicPort,
    ideal,joint as g,network,network_ideal as net,offer_buffer as o,public_frames as f,reader,routing as r,schedule as s,workers as w};
use issued_outputs::AnswerView;
#[cfg(verus_keep_ghost)] use confined_boundary::composition::Transport;
verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Read {pub socket:usize,pub phase:u8,pub offset:usize,pub budget:usize}
pub enum Command {Issue(usize,[u8;32]),Fragment(Read)}
pub enum Part {Bytes(Vec<u8>,bool),Absent,NoApplication,Pending}
pub enum Reply {Issued(usize,usize,[u8;32],Option<Vec<u8>>),Fragment(Read,Part),Unavailable}
pub open spec fn offer(out:Option<Reply>)->Option<o::Reply> {
    match out {Some(Reply::Issued(s,id,k,Some(b)))=>Some(Some((s,id,k,AnswerView::Ready(b@)))),
        Some(Reply::Issued(s,id,k,None))=>Some(Some((s,id,k,AnswerView::Refused))),_=>None}
}
pub open spec fn part(a:Part)->Option<r::Answer> {
    match a {Part::Bytes(b,end)=>Some(r::Answer::Bytes(b@,end)),Part::Absent=>Some(r::Answer::Absent),
        Part::NoApplication=>Some(r::Answer::NoApplication),Part::Pending=>None}
}
pub open spec fn result(k:Read,out:Option<Reply>)->Option<r::Answer> {
    match out {Some(Reply::Fragment(key,p)) if key==k=>match p {
        Part::Bytes(b,end) if b.len()>k.budget || end!=(b.len()<k.budget)=>None,
        Part::NoApplication if k.phase<3=>None,_=>part(p),
    },_=>None}
}
pub open spec fn query(m:ideal::Memory,q:r::Read)->Option<Read> {
    if q.budget==0 || q.address>=m.cursors.len() || q.address>usize::MAX || q.budget>usize::MAX {None}else{
        let c=m.cursors[q.address as int];if c.phase<1 || c.phase>4 || c.offset>usize::MAX {None}else{
            Some(Read{socket:q.address as usize,phase:c.phase as u8,offset:c.offset as usize,budget:q.budget as usize})
        }
    }
}
pub proof fn representable(m:ideal::Memory,q:r::Read)
    ensures match query(m,q) {Some(k)=>k.socket==q.address && k.budget==q.budget && k.budget>0
        && k.socket<m.cursors.len() && k.phase==m.cursors[k.socket as int].phase
        && 1<=k.phase<=4 && k.offset==m.cursors[k.socket as int].offset,_=>true},
{}
pub open spec fn ask(m:net::Sim,n:net::Net,c:Seq<u8>)->Option<Command> {
    match n {net::Net::Launch=>match o::ask(m,n,c){Some((s,k))=>Some(Command::Issue(s,k)),None=>None},
        net::Net::Read(q)=>match query(m.0,q){Some(k)=>Some(Command::Fragment(k)),None=>None}}
}
pub open spec fn generator<P:PublicPort<Command=Command,Reply=Reply>>(rules:o::Rules)->net::Generator<P> {
    net::Generator{ask:|m,n,c|ask(m,n,c),finish:|m:net::Sim,n,c,out|match n{
        net::Net::Launch=>{let f=o::accepted(o::ask(m,n,c),offer(out),rules(m.0.cursors.len()));(m.1+o::encode(f),r::Answer::ZeroBudget)},
        net::Net::Read(q)=>{let answer=match query(m.0,q) {
            Some(k)=>result(k,out).unwrap_or(r::Answer::Absent),
            None=>reader::known(m.0,q).unwrap_or(o::answer(m,q)),
        };(m.1,answer)}
    }}
}
pub open spec fn slice(b:Seq<u8>,k:Read)->r::Answer {
    let rest=b.skip(k.offset as int);let end=rest.len()<k.budget;
    r::Answer::Bytes(if end{rest}else{rest.take(k.budget as int)},end)
}
fn copy(bytes:&[u8])->(v:Vec<u8>) ensures v@==bytes@, {
    let mut v=Vec::new();
    for i in 0..bytes.len() invariant v@==bytes@.take(i as int), {
        v.push(bytes[i]);assert(v@ =~= bytes@.take(i as int+1));
    }
    assert(v@ =~= bytes@);v
}
pub fn flight(f:&Flight,k:Read)->(out:Reply)
    ensures k.budget>0 && (k.phase==1 || k.phase==2) && f.socket()==k.socket && f.phase()==k.phase && k.offset<=f.bytes().len()
        ==> result(k,Some(out))==Some(slice(f.bytes(),k)),
        k.budget==0 || (k.phase!=1 && k.phase!=2) || f.socket()!=k.socket || f.phase()!=k.phase || k.offset>f.bytes().len()
            ==> result(k,Some(out)).is_none(),
{
    if k.budget==0 || (k.phase!=1 && k.phase!=2){return Reply::Fragment(k,Part::Pending);}
    let (_,data)=network::dispatch(f,(k.socket,k.phase,k.offset,k.budget));
    Reply::Fragment(k,match data {Some((b,end))=>Part::Bytes(copy(b),end),None=>Part::Pending})
}
pub fn app(b:&mut Buffer,k:Read)->(out:Reply)
    requires old(b).valid(),
    ensures ({
        let hit=k.budget>0 && (k.phase==3 || k.phase==4) && k.socket==old(b).owner() && k.phase==old(b).phase()
                    && k.offset==old(b).offset() && !old(b).ended();
        &&& final(b).valid() && final(b).wire()==old(b).wire()
        &&& hit ==> result(k,Some(out))==Some(slice(old(b).wire(),k))
        &&& hit ==> final(b).ended()==(old(b).wire().len()-k.offset<k.budget)
        &&& !hit ==> *final(b)==*old(b) && result(k,Some(out)).is_none()
    }),
{
    if k.budget==0 || (k.phase!=3 && k.phase!=4) || !b.at(k.offset){return Reply::Fragment(k,Part::Pending);}
    let data=b.read(k.socket,k.phase,k.budget);
    Reply::Fragment(k,match data {Some((p,end))=>Part::Bytes(copy(p),end),None=>Part::Pending})
}
pub fn issue<S:crate::server::Primitives>(p:&mut S,socket:usize,context:usize,nonce:[u8;32],d:&[[u8;32];4],q:u32,r:u32)
    ->(out:(Option<crate::provider::Held<S::Handshake>>,Reply))
    ensures match out.0 {
        None=>offer(Some(out.1))==Some(Some((socket,context,nonce,AnswerView::Refused))),
        Some(h)=>offer(Some(out.1))==Some(Some((socket,context,nonce,AnswerView::Ready(h.body()))))
            && crate::server::bound::<S>(h.kept(),&nonce,d,q,r) && h.kept().encoded(h.body()),
    },
{
    let (held,public)=crate::offer_relay::issue_fresh(p,socket,context,nonce,d,q,r);
    let body=match public {Some((_,wire_origin::Answer::Ready(b)))=>Some(b),_=>None};
    (held,Reply::Issued(socket,context,nonce,body))
}
pub proof fn live_probe<P:PublicPort<Command=Command,Reply=Reply>>(m:net::Sim,q:r::Read,k:Read,rules:o::Rules,c:Seq<u8>)
    requires query(m.0,q)==Some(k),k.phase==3 || k.phase==4,
        reader::known(m.0,q)==Some(r::Answer::Bytes(seq![],true)),
    ensures (generator::<P>(rules).ask)(m,net::Net::Read(q),c)==Some(Command::Fragment(k)),
{}
pub proof fn rejected(k:Read,wrong:Read,p:Part)
    requires k!=wrong,
    ensures result(k,Some(Reply::Fragment(wrong,p))).is_none(),result(k,Some(Reply::Fragment(k,Part::Pending))).is_none(),
{}
pub proof fn source_slot(l:a::State,k:Read,q:r::Read)
    requires f::faithful(l.0,l.2),query(ideal::project(l.2),q)==Some(k),
    ensures ({
        let v=dispatch::visible(l);let slot=r::slot(v[k.socket as int],k.phase as nat);
        r::answer(v,l.2.c,q)==match slot {r::Slot::Present(b)=>slice(b,k),r::Slot::Absent=>r::Answer::Absent,
            r::Slot::NoApplication=>r::Answer::NoApplication}
    }),
{}
pub open spec fn supplied_part(l:a::State,k:Read,p:Option<r::Answer>)->bool {
    let view=l.0[k.socket as int];
    match r::slot(view,k.phase as nat){
        r::Slot::Present(b)=>p==Some(slice(b,k)),r::Slot::Absent=>p==Some(r::Answer::Absent),
        r::Slot::NoApplication=>p==Some(r::Answer::NoApplication),
    }
}
pub open spec fn reached<P:PublicPort<Command=Command,Reply=Reply>>(l:a::State,x:net::State<P>,rules:o::Rules,act:s::Action,c:net::Coin)->bool {
    let i=l.2.c.len();
    match act {
        s::Action::NextLaunch=>i<usize::MAX && i<l.0.len() && exists|k:[u8;32]| k@==c.1 &&
            l.0[i as int].history.offer==o::accepted(Some((i as usize,k)),offer(Some(#[trigger] P::transition(x.0.1,Command::Issue(i as usize,k)).1)),rules(i)),
        s::Action::Read(q)=>match query(x.1.0,q) {
            Some(k)=>supplied_part(l,k,result(k,Some(P::transition(x.0.1,Command::Fragment(k)).1))),
            None=>q.budget==0 || q.address>=i || l.2.c[q.address as int].phase==0 || l.2.c[q.address as int].phase>=5,
        },_=>true,
    }
}
pub proof fn step<P:PublicPort<Command=Command,Reply=Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,
    act:s::Action,c:net::Coin,b:g::Bytes)
    requires dispatch::related::<P>(l,x),reached::<P>(l,x,rules,act,c),
    ensures ({
        let(n,p,privs)=a::world::<D>()(l,b,act,());let(m,q,privt)=net::world::<P,D>(l.1,generator::<P>(rules))(x,b,act,c);
        &&& p==q && privs==privt && dispatch::related::<P>(n,m) && n.2.h==l.2.h.push(g::Round{signal:b,public:p,private:privs})
        &&& !(act is NextLaunch) ==> m.1.1==x.1.1
    }),
{
    let gen=generator::<P>(rules);let n=a::world::<D>()(l,b,act,()).0;let m=net::world::<P,D>(l.1,gen)(x,b,act,c).0;
    let i=l.2.c.len();let v=dispatch::visible(l);
    net::transition::<P,D>(l,x,gen,act,b,c);f::preserved::<D>(l.0,l.1,l.2,b,act);
    match act {
        s::Action::NextLaunch=>{
            let k=choose|k:[u8;32]|k@==c.1 && l.0[i as int].history.offer==
                o::accepted(Some((i as usize,k)),offer(Some(#[trigger] P::transition(x.0.1,Command::Issue(i as usize,k)).1)),rules(i));
            o::challenge(x.1,k);
            let fresh=l.0[i as int].history.offer;
            if let Some(Reply::Issued(_,_,_,Some(body)))=Some(P::transition(x.0.1,Command::Issue(i as usize,k)).1) {
                if confined_boundary::offer::valid(body@) {
                    let wire=confined_boundary::effects::frame(body@);crate::read::bounded(rules(i),wire,wire.len());
                }
            }
            assert(fresh.is_none() || fresh.unwrap().len()<=16564);
            o::append(x.1.1,i,fresh);
            assert(dispatch::visible(n) =~= v.push(l.0[i as int]));
            assert(m.1.1==x.1.1+o::encode(fresh));
            assert forall|j:int|0<=j<dispatch::visible(n).len() implies
                #[trigger] dispatch::visible(n)[j].history.offer==o::slot(m.1.1,j as nat) by {
                if j<i {assert(v[j].history.offer==o::slot(x.1.1,j as nat));}
            }
        },
        s::Action::Read(q)=>{
            if let Some(k)=query(x.1.0,q) {source_slot(l,k,q);assert(v[k.socket as int]==l.0[k.socket as int]);}
            else if reader::known(x.1.0,q).is_some(){reader::exact(l.0,l.2,q);}
            else {assert(v[q.address as int].history.offer==o::slot(x.1.1,q.address));}
        },_=>{},
    }
    assert(n.2.h.drop_last() =~= l.2.h);
}
pub open spec fn supply<P:PublicPort<Command=Command,Reply=Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)->bool decreases t.len() {
    if t.len()==0 || u.len()==0{true}else{match a::env(z,l.0.len())(l.2.h) {None=>true,Some((b,signal))=>{
        let act=(z.host)(g::host_history(l.2.h),signal);
        reached::<P>(l,x,rules,act,u[0]) &&
            supply::<P,D>(a::world::<D>()(l,b,act,()).0,net::world::<P,D>(l.1,generator::<P>(rules))(x,b,act,u[0]).0,rules,z,t.skip(1),u.skip(1))
    }}}
}
pub proof fn histories<P:PublicPort<Command=Command,Reply=Reply>,D:Hash>(l:a::State,x:net::State<P>,rules:o::Rules,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)
    requires dispatch::related::<P>(l,x),t.len()==u.len(),supply::<P,D>(l,x,rules,z,t,u),
    ensures g::run(a::world::<D>(),a::env(z,l.0.len()),z.host,l,l.2.h,t)==
        g::run(net::world::<P,D>(l.1,generator::<P>(rules)),a::env(z,l.0.len()),z.host,x,l.2.h,u),
    decreases t.len(),
{
    if t.len()>0 {if let Some((b,signal))=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),signal);step::<P,D>(l,x,rules,act,u[0],b);
        let n=a::world::<D>()(l,b,act,()).0;let m=net::world::<P,D>(l.1,generator::<P>(rules))(x,b,act,u[0]).0;
        assert(b==signal);histories::<P,D>(n,m,rules,z,t.skip(1),u.skip(1));
    }}
}

// A returned fragment from an enrolled endpoint discharges the corresponding
// single-row operand test using the actual numerical packet and transport laws.
pub open spec fn worker_part(v:crate::two::View,k:Read,p:Option<r::Answer>)->bool {
    match r::slot(v,k.phase as nat) {r::Slot::Present(b)=>p==Some(slice(b,k)),
        r::Slot::Absent=>p==Some(r::Answer::Absent),r::Slot::NoApplication=>p==Some(r::Answer::NoApplication)}
}
pub proof fn flight_row<N:roster::noise::Primitives>(worker:w::Worker,h:w::Views,j:nat,k:Read,p:Option<r::Answer>,
    a:Seq<u8>,b:Seq<u8>,trace:crate::operands::Trace,f:&Flight)
    requires crate::operands::aligned::<N>(worker,h,j,a,b,trace),k.phase==1 || k.phase==2,
        k.socket==f.socket(),k.phase==f.phase(),k.budget>0,k.offset<=f.bytes().len(),p==Some(slice(f.bytes(),k)),
        ({
            let selected=(worker.choose)(h);let rules=(selected.policies)(roster::product::rows::context(worker.law,j));
            let key=worker.law.setup(roster::product::rows::key(worker.law,j)).public().names.1;
            let hist=crate::operands::projected(rules,key,a,b);
            (if k.phase==1{hist.first}else{hist.second})==Some(f.bytes())
        }),
    ensures worker_part(w::view::<N>(worker,h,j,false),k,p),
{crate::operands::packets::<N>(worker,h,j,a,b,trace);}
pub proof fn traffic_row<N:roster::noise::Primitives,D:Hash>(worker:w::Worker,h:w::Views,j:nat,req:u32,res:u32,
    client:confined_boundary::noise_nk::Channel<N>,server:confined_boundary::noise_nk::Channel<N>,
    buf:&Buffer,k:Read,p:Option<r::Answer>)
    requires crate::slots::enrolled::<N>(worker,h,j,req,res,client,server),k.phase==3 || k.phase==4,
        k.socket==buf.owner(),k.phase==buf.phase(),k.offset==buf.offset(),k.budget>0,buf.valid(),!buf.ended(),
        p==Some(slice(buf.wire(),k)),buf.wire()==if k.phase==3 {
            crate::generator::frame::<N>(client.send_key(),roster::Direction::Initiator,req)
        }else{crate::generator::frame::<N>(server.send_key(),roster::Direction::Responder,res)},
    ensures worker_part(w::view::<N>(worker,h,j,false),k,p),
{
    let request=crate::generator::frame::<N>(client.send_key(),roster::Direction::Initiator,req);
    let response=crate::generator::frame::<N>(server.send_key(),roster::Direction::Responder,res);
    crate::slots::alternate::<N,D>(worker,h,j,req,res,client,server,request,response,confined_boundary::effects::frame(D::digest(response.skip(4))@));
}
pub proof fn address_row(l:a::State,k:Read,p:Option<r::Answer>,v:crate::two::View)
    requires k.socket<l.0.len(),l.0[k.socket as int]==v,worker_part(v,k,p),
    ensures supplied_part(l,k,p),
{}
// An enumerated alternate-arm trial has the actual roster's views and public launch barrier.
pub proof fn sampled<N:roster::noise::Primitives,P:PublicPort<Command=Command,Reply=Reply>,D:Hash>(sources:s::Sources,
    idx:Seq<crate::addressed::Address>,q:crate::queue_game::State<()>,z:s::Schedule,n:nat,row:w::Rows,port:P::State,
    tape:Seq<net::Coin>,rules:o::Rules)
    requires tape.len()==n,({
        let ws=s::roster::<D>(sources,idx,q,z,n);let t=a::trial(w::views::<N>(ws,row,false),idx,q,z,n);
        &&& crate::rows::in_range(ws,row)
        &&& forall|i:int|0<=i<ws.len() ==> roster::support::supported::<N>(#[trigger] ws[i])
        &&& supply::<P,D>(t.state,net::initial::<P>(q,port),rules,z,t.tape,tape)
    }),
    ensures ({
        let ws=s::roster::<D>(sources,idx,q,z,n);let t=a::trial(w::views::<N>(ws,row,false),idx,q,z,n);
        g::run(net::world::<P,D>(idx,generator::<P>(rules)),t.env,t.host,net::initial::<P>(q,port),seq![],tape)
            ==s::online::<N,D>(sources,row,idx,q,z,n,false).cut.state.h
    }),
{
    let ws=s::roster::<D>(sources,idx,q,z,n);let v=w::views::<N>(ws,row,false);let t=a::trial(v,idx,q,z,n);
    crate::rows::views::<N>(ws,row,false);dispatch::initial::<P>(v,idx,q,port);
    histories::<P,D>(t.state,net::initial::<P>(q,port),rules,z,t.tape,tape);a::online::<N,D>(sources,row,idx,q,z,n,false);
}
}
