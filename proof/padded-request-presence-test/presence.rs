//! What a single addressed phase-three probe sees after opposite private admission decisions.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,packet_game};
use crate::{actors as a,delayed,frame_backend as b,ideal,interleaved as i,joint,machine as m,pending,
    schedule,timed,wire_port as wire};
use roster::{duplex::Frame,routing,selected::Send,traffic_keys};
verus! {
pub open spec fn accepted()->Seq<u8> {seq![90u8,78,82,49,0,0,0,1]}
pub open spec fn rejected()->Seq<u8> {seq![90u8,78,82,49,0,0,0,0]}
pub fn example()->(s:Send)
    ensures delayed::matches_body(s,16392,accepted()),delayed::stock_operand(16392,accepted()).is_some(),
        delayed::stock_operand(16392,rejected()).is_none(),
{
    let body=[90u8,78,82,49,0,0,0,1];
    proof {assert(body@ =~= accepted());}
    let s=delayed::prepare_body(16392,&body).unwrap();
    proof {assert(exists|v:Send|delayed::matches_body(v,16392,accepted()));}
    s
}
pub type Z=i::Setup<b::Tickets,b::Permit>;
pub type U=i::State<b::Tickets,b::Permit>;
pub open spec fn after(z:Z,u:U,cs:Seq<m::Channel>,k:wire::Read,body:Seq<u8>)->U {
    let p=i::plan(z,u,body,timed::Action::Begin(k));let ch=cs[k.socket as int];
    match p {i::Plan::Request(n,op,req)=>i::sent_request(u,n,m::seal(ch,m::Direction::Request,op),req),_=>u}
}
pub open spec fn seen<D:Hash>(z:Z,u:U,k:wire::Read,body:Seq<u8>,signal:Seq<u8>)->a::Event{
    i::visible::<D,_,_>(z,u,body,signal,timed::Action::Begin(k)).history.last().public
}
pub open spec fn frame(ch:m::Channel,body:Seq<u8>)->Frame{
    m::seal(ch,m::Direction::Request,delayed::stock_operand(16392,body))
}
pub open spec fn emitted(e:a::Event,k:wire::Read)->bool{
    match e {timed::Visible::Returned(j,schedule::Public::Read(q,routing::Answer::Bytes(bytes,false)))=>
        j==k && q==pending::query(k) && bytes.len()==1,_=>false}
}
// Both private bodies have the same public signal and chosen read. After the internal
// send step, the accepted frame supplies the byte returned by the physical backend.
pub proof fn probe<D:Hash>(setup:Z,u:U,cs:Seq<m::Channel>,k:wire::Read,signal:Seq<u8>,byte:Vec<u8>,witness:Send)
    requires k.socket<u.seats.len(),k.socket<cs.len(),k.phase==3,k.offset==0,k.budget==1,
        u.seats[k.socket as int].phase is Request,cs[k.socket as int].state.keys.is_some(),
        (setup.route)(i::phases(u),joint::host_history(u.history),timed::Action::Begin(k))==i::Job::Request(k.socket as nat),
        u.tape.len()>0,u.tape[0] is Read,b::admitted(u.actor.0,timed::Mode::Begin,k),
        wire::query(ideal::project(u.app),pending::query(k))==Some(k),
        delayed::matches_body(witness,16392,accepted()),byte@==frame(cs[k.socket as int],accepted()).unwrap().take(1),
    ensures ({
        let z=i::backed(setup);let yes=after(z,u,cs,k,accepted());let no=after(z,u,cs,k,rejected());
        &&& yes.history==no.history && yes.actor==no.actor && yes.tape==no.tape
        &&& emitted(seen::<D>(z,yes,k,accepted(),signal),k)
        &&& seen::<D>(z,no,k,rejected(),signal)==timed::Visible::Returned(k,schedule::Public::Read(pending::query(k),routing::Answer::Absent))
    }),
{
    let z=i::backed(setup);let ch=cs[k.socket as int];let bytes=frame(ch,accepted()).unwrap();
    assert(exists|v:Send|delayed::matches_body(v,16392,accepted()));
    assert(delayed::stock_operand(16392,rejected()).is_none());
    let yes=after(z,u,cs,k,accepted());let no=after(z,u,cs,k,rejected());
    let yes_views=i::views(yes);let yes_phases=i::phases(yes);
    assert(yes_views[k.socket as int].traffic.unwrap().0==Some(bytes));
    assert(i::views(no)[k.socket as int].traffic.unwrap().0.is_none());
    assert(bytes.len()>=4);assert(bytes.skip(0) =~= bytes);
    let data=pending::Returned::Data(byte,false);
    assert(b::backed(k,bytes,data));assert(exists|v:pending::Returned|b::backed(k,bytes,v));
    let chosen=choose|v:pending::Returned|b::backed(k,bytes,v);
    i::physical_return::<D,_,_>(z,yes,accepted(),signal,timed::Action::Begin(k),k,chosen);
    i::physical_return::<D,_,_>(z,no,rejected(),signal,timed::Action::Begin(k),k,pending::Returned::Absent);
}
// The first machine command handles the private submission without appending a public row.
pub proof fn two_steps<D:Hash>(setup:Z,u:U,cs:Seq<m::Channel>,k:wire::Read,body:Seq<u8>,signal:Seq<u8>)
    requires k.socket<cs.len(),k.socket<u.seats.len(),u.seats[k.socket as int].phase is Request,
        i::turn(i::backed(setup),u)==Some((body,signal,timed::Action::Begin(k))),
        (setup.route)(i::phases(u),joint::host_history(u.history),timed::Action::Begin(k))==i::Job::Request(k.socket as nat),
        (setup.route)(i::phases(after(i::backed(setup),u,cs,k,body)),joint::host_history(u.history),timed::Action::Begin(k))==i::Job::Public,
    ensures ({
        let z=i::backed(setup);let driver=i::driver::<D,_,_>(z);let state=m::State{local:u,phases:i::phases(u)};
        let run=m::run(cs,driver,state,2);
        &&& run.history.last().public==seen::<D>(z,after(z,u,cs,k,body),k,body,signal)
        &&& run.history.drop_last()==u.history
    }),
{
    let z=i::backed(setup);let driver=i::driver::<D,_,_>(z);let state=m::State{local:u,phases:i::phases(u)};
    let next=m::step(cs,driver,state,(driver.choose)(u).unwrap());
    assert(next.local==after(z,u,cs,k,body));
    assert(i::turn(z,next.local)==Some((body,signal,timed::Action::Begin(k))));
    let out=i::visible::<D,_,_>(z,next.local,body,signal,timed::Action::Begin(k));
    assert((driver.choose)(next.local)==Some(m::Command::Local));
    assert(m::step(cs,driver,next,m::Command::Local).local==out);
    reveal_with_fuel(m::run,3);
    assert(m::run(cs,driver,state,2)==out);
    assert(out.history.drop_last() =~= u.history);
}
// Count both experiments on the complete paired population. Each row carries
// the full pre-probe view and simulator coins. A single program gets only that view.
pub struct Row<V>{pub weight:nat,pub left:V,pub right:V,pub actual_left:bool,pub actual_right:bool}
pub open spec fn weighted<V>(rows:Seq<Row<V>>,event:spec_fn(Row<V>)->bool)->nat decreases rows.len(){
    if rows.len()==0{0}else{weighted(rows.drop_last(),event)+if event(rows.last()){rows.last().weight}else{0}}
}
pub proof fn uniform<V>(rows:Seq<Row<V>>,program:spec_fn(V)->bool)
    ensures weighted(rows,|r:Row<V>|r.actual_left && !r.actual_right && r.left==r.right)
        <=weighted(rows,|r:Row<V>|r.actual_left && !program(r.left))+weighted(rows,|r:Row<V>|!r.actual_right && program(r.right)),
    decreases rows.len(),
{if rows.len()>0 {uniform(rows.drop_last(),program);}}

proof fn visible_variation<V>(rows:Seq<Row<V>>,program:spec_fn(V)->bool)
    ensures weighted(rows,|r:Row<V>|program(r.left))<=weighted(rows,|r:Row<V>|program(r.right))+weighted(rows,|r:Row<V>|r.left!=r.right),
    decreases rows.len(),
{if rows.len()>0 {visible_variation(rows.drop_last(),program);}}
// This lower bound compares marginal acceptance gaps, including every unqualified row.
pub proof fn margins<V>(rows:Seq<Row<V>>,program:spec_fn(V)->bool)
    ensures ({
        let left=weighted(rows,|r:Row<V>|r.actual_left);let right=weighted(rows,|r:Row<V>|r.actual_right);
        let il=weighted(rows,|r:Row<V>|program(r.left));let ir=weighted(rows,|r:Row<V>|program(r.right));
        let dl=roster::traffic::dist(left,il);let dr=roster::traffic::dist(right,ir);
        &&& left<=right+weighted(rows,|r:Row<V>|r.left!=r.right)+dl+dr
        &&& left<=right+weighted(rows,|r:Row<V>|r.left!=r.right)+2*(if dl>=dr{dl}else{dr})
    }),
{visible_variation(rows,program);}
}
