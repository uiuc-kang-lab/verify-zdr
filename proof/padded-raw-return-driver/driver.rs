//! A single bit-independent driver copies physical returns from machine-published frames.
use vstd::prelude::*;
use confined_boundary::stream::Raw;
use roster::{duplex::Frame,noise,support,traffic,two};
use crate::{actors as a,demand,hybrid,ideal,joint as g,machine as m,normalized,pending,prices,
    raw_experiment as ex,raw_history as h,schedule,timed,wire_port::{self,Read}};
verus! {
pub enum Returned{Bytes(Seq<u8>),Eof,Interrupted,Failed}
pub enum Visible{Physical(Read,usize,usize,Returned),Application(a::Event)}
pub type Full=g::History<Visible>;
pub type Public=g::HostHistory<Visible>;
pub open spec fn event(e:h::Event)->Visible{match e{
    h::Event::Application(a)=>Visible::Application(a),h::Event::Physical(p)=>Visible::Physical(p.ticket,p.cut,p.demand,
        match p.returned{demand::RawRow::Bytes(b)=>Returned::Bytes(b@),demand::RawRow::Eof=>Returned::Eof,
            demand::RawRow::Interrupted=>Returned::Interrupted,demand::RawRow::Failed=>Returned::Failed})}}
pub open spec fn full(h:h::Full)->Full{h.map(|_,r:g::Round<h::Event>|g::Round{signal:r.signal,public:event(r.public),private:r.private})}
pub open spec fn public(h:h::Public)->Public{h.map(|_,r:(g::Bytes,h::Event)|(r.0,event(r.1)))}
pub struct Observer{
    pub env:spec_fn(Full)->(Option<(g::Bytes,g::Bytes)>,crate::mixed::Trace),
    pub host:spec_fn(Public,g::Bytes)->(h::Choice,crate::mixed::Trace),
    pub vote:spec_fn(Full,Map<nat,g::Bytes>,Map<nat,Seq<g::PrivateReply>>)->(bool,crate::mixed::Trace),
}
pub open spec fn lift(z:Observer)->h::Observer{h::Observer{env:|r|(z.env)(full(r)),host:|r,t|(z.host)(public(r),t),
    vote:|r,s,i|(z.vote)(full(r),s,i)}}
pub enum Geometry{Bytes(usize),Eof,Interrupted,Failed}
pub enum Problem{Ticket,Cursor,Frame,Finished,Geometry,Representation,Application}
pub type Bank=Map<(nat,u8),Frame>;
pub open spec fn published(bank:Bank,e:m::Event)->Bank{
    match e{m::Event::Launched(j,h,_)=>bank.insert((j,1),h.first).insert((j,2),h.second),
        m::Event::Sent(j,d,f)=>bank.insert((j,match d{m::Direction::Request=>3u8,m::Direction::Response=>4u8}),f),
        _=>bank}
}
pub struct Lane{pub ticket:Read,pub have:usize,pub closed:bool}
pub struct Tick<K,C,G>{pub ordinary:(K,C),pub geometry:G}
pub struct State<T,B,K,C,G>{pub core:T,pub actor:a::System<B>,pub bank:Bank,pub lanes:Seq<Lane>,
    pub history:h::Full,pub tape:Seq<Tick<K,C,G>>,pub problem:Option<Problem>}
#[verifier::reject_recursive_types(T)] #[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(B)] #[verifier::reject_recursive_types(C)] #[verifier::reject_recursive_types(G)]
pub struct Setup<T,K,B,C,G>{
    pub base:ex::Runtime<T,K,B,C>,pub observer:Observer,
    pub command:spec_fn(T,g::Bytes,timed::Action<a::Command>)->m::Command,
    // Install only the event returned by this arm's machine. The identity is appropriate
    // when the historical core already contains that view.
    pub ingest:spec_fn(T,m::Event)->T,
    pub geometry:spec_fn(Public,Read,usize,usize,G)->Geometry,
    pub rejected_vote:bool,
}
pub open spec fn initial<T,B,K,C,G>(core:T,actor:a::System<B>,keys:Seq<Read>,hist:h::Full,tape:Seq<Tick<K,C,G>>)->State<T,B,K,C,G>{
    State{core,actor,bank:Map::empty(),lanes:keys.map(|_,k:Read|Lane{ticket:k,have:0,closed:false}),history:hist,tape,problem:None}
}
pub open spec fn stop<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>)->bool{
    s.problem.is_some() || s.tape.len()==0 || h::turn(lift(p.observer),s.history).0.is_none()
}
pub open spec fn selector<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>)->Option<m::Command>{
    if stop(p,s){None}else{let(b,_,choice)=h::turn(lift(p.observer),s.history).0.unwrap();
        Some(match choice{h::Choice::Original(act)=>(p.command)(s.core,b,act),_=>m::Command::Local})}
}
pub open spec fn vector(xs:Seq<u8>)->Option<Vec<u8>>{
    if exists|v:Vec<u8>|v@==xs{Some(choose|v:Vec<u8>|v@==xs)}else{None}
}
pub fn copy(frame:&[u8],cut:usize,n:usize)->(v:Vec<u8>)
    requires cut<=frame.len(),n<=frame.len()-cut,
    ensures v@==frame@.subrange(cut as int,cut as int+n),vector(frame@.subrange(cut as int,cut as int+n)).is_some(),
{
    let v=vstd::slice::slice_to_vec(vstd::slice::slice_subrange(frame,cut,cut+n));
    proof{assert(exists|w:Vec<u8>|w@==v@);}v
}
pub open spec fn raw(k:Read,bytes:Seq<u8>,cut:usize,ask:usize,g:Geometry)->Result<h::Physical,Problem>{
    let ok=|r:demand::RawRow|Ok(h::Physical{ticket:k,cut,demand:ask,returned:r});
    match g {
        Geometry::Bytes(n)=>if n==0 || n>ask || cut+n>bytes.len(){Err(Problem::Geometry)}else{
            match vector(bytes.subrange(cut as int,cut+n)){Some(v)=>ok(demand::RawRow::Bytes(v)),None=>Err(Problem::Representation)}},
        Geometry::Eof=>ok(demand::RawRow::Eof),Geometry::Interrupted=>ok(demand::RawRow::Interrupted),Geometry::Failed=>ok(demand::RawRow::Failed),
    }
}
pub proof fn payload(k:Read,bytes:Seq<u8>,cut:usize,ask:usize,n:usize)
    ensures raw(k,bytes,cut,ask,Geometry::Bytes(n)) matches Ok(p) ==> p.ticket==k && p.cut==cut && p.demand==ask &&
        (p.returned matches demand::RawRow::Bytes(b) && b@==bytes.subrange(cut as int,cut as int+n) && b.len()==n && 0<n<=ask),
{}
pub open spec fn receive<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,e:m::Event)->Result<State<T,B,K,C,G>,Problem>{
    let(b,signal,choice)=h::turn(lift(p.observer),s.history).0.unwrap();let x=s.tape[0];
    match choice {
        h::Choice::Original(act)=>{
            if !ex::separate(act,s.lanes.len()){Err(Problem::Ticket)}else{
            let core=(p.ingest)(s.core,e);let w=timed::lift(p.base.core,p.base.memory,a::policy(p.base.config,p.base.ports),true);
            let(n,r,private)=w((core,s.actor),b,act,x.ordinary);
            Ok(State{core:n.0,actor:n.1,history:s.history.push(h::ordinary(signal,r,private)),bank:published(s.bank,e),tape:s.tape.skip(1),..s})}
        },
        h::Choice::Receive(k) | h::Choice::Finish(k)=>{
            let j=k.socket as int;let addr=(k.socket as nat,k.phase);
            let bytes=s.bank[addr].unwrap();let l=s.lanes[j];
            let cap=if bytes.len()-k.offset<k.budget{(bytes.len()-k.offset) as usize}else{k.budget};
            let cut=(k.offset+l.have) as usize;let ask=(cap-l.have) as usize;
            if !(e is Local){Err(Problem::Application)}
            else if j>=s.lanes.len() || l.ticket!=k || k.budget==0{Err(Problem::Ticket)}
            else if wire_port::query((p.base.memory)(s.core),pending::query(k))!=Some(k){Err(Problem::Cursor)}
            else if !s.bank.contains_key(addr) || s.bank[addr].is_none() || bytes.len()>usize::MAX || k.offset>bytes.len(){Err(Problem::Frame)}
            else if l.closed || l.have>cap{Err(Problem::Finished)}
            else if choice is Receive {
                if ask==0{Err(Problem::Finished)}else{
                let g=(p.geometry)(public(g::host_history(s.history)),k,cut,ask,x.geometry);
                match raw(k,bytes,cut,ask,g){
                    Err(problem)=>Err(problem),
                    Ok(physical)=>{let lane=match g{Geometry::Bytes(n)=>Lane{have:(l.have+n) as usize,..l},
                        Geometry::Eof | Geometry::Failed=>Lane{closed:true,..l},Geometry::Interrupted=>l};
                        Ok(State{history:s.history.push(h::row(signal,physical)),lanes:s.lanes.update(j,lane),tape:s.tape.skip(1),..s})}
                }
            }}else if ask!=0{Err(Problem::Finished)}else{
                let xs=bytes.subrange(k.offset as int,cut as int);
                match vector(xs){None=>Err(Problem::Representation),Some(v)=>{
                    let out=pending::Returned::Data(v,l.have<k.budget);
                    let(n,r,private)=timed::returned(p.base.core,a::policy(p.base.config,p.base.ports),s.core,s.actor,k,pending::Event::Complete(k,out),b,x.ordinary.0,true);
                    Ok(State{history:s.history.push(h::ordinary(signal,r,private)),core:n.0,actor:n.1,lanes:s.lanes.update(j,Lane{closed:true,..l}),tape:s.tape.skip(1),..s})
                }}
            }
        }
    }
}
pub open spec fn accept<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,e:m::Event)->State<T,B,K,C,G>{
    if stop(p,s){s}else{match receive(p,s,e){Ok(n)=>n,Err(v)=>State{problem:Some(v),..s}}}
}
pub open spec fn vote<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>)->bool{
    match s.problem{Some(_)=>p.rejected_vote,None=>h::score(p.base.config,lift(p.observer),s.history,
        s.tape.len()>0 && h::turn(lift(p.observer),s.history).0.is_none()).0}
}
pub open spec fn driver<T,K,B,C,G>(p:Setup<T,K,B,C,G>)->m::Driver<State<T,B,K,C,G>>{
    m::Driver{choose:|s|selector(p,s),receive:|s,e|accept(p,s,e),vote:|s|vote(p,s)}
}
pub proof fn adaptive<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,k:Read)
    requires !stop(p,s),h::turn(lift(p.observer),s.history).0.unwrap().2==h::Choice::Receive(k),receive(p,s,m::Event::Local).is_ok(),
    ensures ({let row=receive(p,s,m::Event::Local)->Ok_0;let last=row.history.last();
        &&& last.public is Physical && last.public->Physical_0.ticket==k && last.private.len()==0
        &&& row.history.drop_last()==s.history && row.core==s.core && row.actor==s.actor && row.bank==s.bank
        &&& (driver(p).receive)(s,m::Event::Local)==row && (driver(p).choose)(s)==Some(m::Command::Local)
        &&& (driver(p).vote)(row)==h::score(p.base.config,lift(p.observer),row.history,row.tape.len()>0 && h::turn(lift(p.observer),row.history).0.is_none()).0
    }),
{
    let row=receive(p,s,m::Event::Local)->Ok_0;assert(row.history.drop_last() =~= s.history);
    let cut=row.history.last().public->Physical_0.cut;let ask=row.history.last().public->Physical_0.demand;
    let l=s.lanes[k.socket as int];let bytes=s.bank[(k.socket as nat,k.phase)].unwrap();
    let cap=if bytes.len()-k.offset<k.budget{(bytes.len()-k.offset) as usize}else{k.budget};
    let g=(p.geometry)(public(g::host_history(s.history)),k,(k.offset+l.have) as usize,(cap-l.have) as usize,s.tape[0].geometry);
    match g {Geometry::Bytes(_)=>{},Geometry::Eof=>{},Geometry::Interrupted=>{},Geometry::Failed=>{}}
}
pub enum Difference{Unsupported,Geometry,Payload}
pub open spec fn classify(k:Read,cut:usize,ask:usize,frame:Seq<u8>,shape:Geometry,o:demand::Observation)->Option<Difference>{
    match o{demand::Observation::Raw(j,at,n,r) if k==j && cut==at && ask==n=>match (shape,r){
        (Geometry::Bytes(t),demand::RawRow::Bytes(b)) if 0<t<=ask && t==b.len() && cut+t<=frame.len()=>{
            if b@!=frame.subrange(cut as int,cut as int+b.len()){Some(Difference::Payload)}else{None}},
        (Geometry::Eof,demand::RawRow::Eof) | (Geometry::Interrupted,demand::RawRow::Interrupted) |
        (Geometry::Failed,demand::RawRow::Failed)=>None,_=>Some(Difference::Geometry)},
        demand::Observation::Idle=>Some(Difference::Unsupported),_=>Some(Difference::Geometry)}
}
pub proof fn source<S:Raw>(before:&demand::Lane<S>,after:&demand::Lane<S>,k:Read,at:usize,ask:usize,b:Vec<u8>,n:usize)
    requires demand::effect(before,after,demand::Action::Receive,demand::Observation::Raw(k,at,ask,demand::RawRow::Bytes(b))),
    ensures ({
        let o=demand::Observation::Raw(k,at,ask,demand::RawRow::Bytes(b));
        &&& n==b.len() ==> classify(k,at,ask,before.frame(),Geometry::Bytes(n),o)==(if after.failed(){Some(Difference::Payload)}else{None})
        &&& n!=b.len() ==> classify(k,at,ask,before.frame(),Geometry::Bytes(n),o)==Some(Difference::Geometry)
        &&& classify(k,at,ask,before.frame(),Geometry::Bytes(n),o).is_none() ==> (raw(k,before.frame(),at,ask,Geometry::Bytes(n)) matches Ok(p)
            && (p.returned matches demand::RawRow::Bytes(v) && v@==b@))
    }),
{
    if n==b.len(){
        assert(before.prefix().len()+ask==before.cap());assert(before.cap()<=before.frame().len()-k.offset);
        if !after.failed(){assert(exists|v:Vec<u8>|v@==before.frame().subrange(at as int,at as int+n));}
    }
}
pub proof fn comparison<N:noise::Primitives,T,K,B,C,G>(roster:hybrid::Roster,p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,fuel:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,hybrid::valid::<N,_>(roster,seq![],driver(p),s,fuel),normalized::priced::<N,_>(roster,seq![],driver(p),s,fuel,d,caps),
    ensures d*traffic::dist(hybrid::score::<N,_>(roster,seq![],driver(p),s,fuel,true),hybrid::score::<N,_>(roster,seq![],driver(p),s,fuel,false))
        <=support::mass(hybrid::laws(roster))*prices::total(caps),
{normalized::comparison::<N,_>(roster,driver(p),s,fuel,d,caps);}
}
verus! {
pub open spec fn native<T,K,B,C,G>(p:Setup<T,K,B,C,G>)->ex::Runtime<T,K,B,C>{
    ex::Runtime{observer:lift(p.observer),..p.base}
}
pub proof fn same_observer(z:Observer,left:h::Full,right:h::Full,c:a::Config,ended:bool)
    requires full(left)==full(right),
    ensures h::turn(lift(z),left)==h::turn(lift(z),right),
        h::score(c,lift(z),left,ended).0==h::score(c,lift(z),right,ended).0,
        public(g::host_history(left))==public(g::host_history(right)),
    decreases left.len(),
{
    assert(public(g::host_history(left)) =~= g::host_history(full(left)));
    assert(public(g::host_history(right)) =~= g::host_history(full(right)));
    project(left,right);
}
proof fn project(left:h::Full,right:h::Full)
    requires full(left)==full(right),ensures h::project(left)==h::project(right),decreases left.len(),
{
    assert(full(left).len()==left.len());assert(full(right).len()==right.len());assert(left.len()==right.len());
    reveal_with_fuel(h::project,2);
    if left.len()>0{
        assert(full(left.drop_last()) =~= full(left).drop_last());
        assert(full(right.drop_last()) =~= full(right).drop_last());
        project(left.drop_last(),right.drop_last());assert(full(left).last()==full(right).last());
        let i=left.len() as int-1;assert(left.len()==right.len());
        assert(full(left)[i].signal==left.last().signal && full(left)[i].private==left.last().private && full(left)[i].public==event(left.last().public));
        assert(full(right)[i].signal==right.last().signal && full(right)[i].private==right.last().private && full(right)[i].public==event(right.last().public));
        match (left.last().public,right.last().public){(h::Event::Application(x),h::Event::Application(y))=>{
            assert(x==y);assert(left.last().signal==right.last().signal && left.last().private==right.last().private);
            let last=g::Round{signal:left.last().signal,public:x,private:left.last().private};
            assert(h::project(left)==h::project(left.drop_last()).push(last));
            assert(h::project(right)==h::project(right.drop_last()).push(last));
        },(h::Event::Physical(_),h::Event::Physical(_))=>{
            assert(h::project(left)==h::project(left.drop_last()));assert(h::project(right)==h::project(right.drop_last()));
        },_=>{assert(false);}}
    }
}
pub open spec fn frame<T,B,K,C,G>(s:State<T,B,K,C,G>,k:Read)->Seq<u8>{s.bank[(k.socket as nat,k.phase)].unwrap()}
pub open spec fn cap(k:Read,f:Seq<u8>)->usize{if f.len()-k.offset<k.budget{(f.len()-k.offset) as usize}else{k.budget}}
pub open spec fn cut<T,B,K,C,G>(s:State<T,B,K,C,G>,k:Read)->usize{(k.offset+s.lanes[k.socket as int].have) as usize}
pub open spec fn ask<T,B,K,C,G>(s:State<T,B,K,C,G>,k:Read)->usize{(cap(k,frame(s,k))-s.lanes[k.socket as int].have) as usize}
pub open spec fn raw_ready<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,k:Read)->bool{
    let j=k.socket as int;let l=s.lanes[j];let f=frame(s,k);
    j<s.lanes.len() && l.ticket==k && k.budget>0 && !l.closed &&
        wire_port::query((p.base.memory)(s.core),pending::query(k))==Some(k) &&
        s.bank.contains_key((k.socket as nat,k.phase)) && s.bank[(k.socket as nat,k.phase)].is_some() &&
        k.offset<=f.len()<=usize::MAX && l.have<cap(k,f)
}
pub open spec fn measure<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,k:Read)->Geometry{
    (p.geometry)(public(g::host_history(s.history)),k,cut(s,k),ask(s,k),s.tape[0].geometry)
}
pub open spec fn difference<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,k:Read,o:demand::Observation)->Option<Difference>{
    if !raw_ready(p,s,k){Some(Difference::Unsupported)}
    else{classify(k,cut(s,k),ask(s,k),frame(s,k),measure(p,s,k),o)}
}
pub proof fn kernel<T,K,B,C,G>(p:Setup<T,K,B,C,G>,q:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,r:State<T,B,K,C,G>,k:Read)
    requires p.geometry==q.geometry,public(g::host_history(s.history))==public(g::host_history(r.history)),
        cut(s,k)==cut(r,k),ask(s,k)==ask(r,k),s.tape[0].geometry==r.tape[0].geometry,
    ensures measure(p,s,k)==measure(q,r,k),
{}
proof fn extend(a:h::Full,b:h::Full,x:g::Round<h::Event>,y:g::Round<h::Event>)
    requires full(a)==full(b),x.signal==y.signal,x.private==y.private,event(x.public)==event(y.public),
    ensures full(a.push(x))==full(b.push(y)),
{
    assert(full(a.push(x)).drop_last() =~= full(a));assert(full(b.push(y)).drop_last() =~= full(b));
    let l=full(a.push(x));let r=full(b.push(y));
    assert(l.last()==r.last());assert(l =~= l.drop_last().push(l.last()));assert(r =~= r.drop_last().push(r.last()));
}
pub proof fn received<S:Raw,T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,actual:ex::State<S,T,B>,
    tick:ex::Tick<S,K,C>,k:Read,at:usize,requested:usize,r:demand::RawRow)
    requires !stop(p,s),full(actual.history)==full(s.history),actual.actor==s.actor,actual.core==s.core,
        h::turn(lift(p.observer),s.history).0.unwrap().2==h::Choice::Receive(k),
        tick.observed==demand::Observation::Raw(k,at,requested,r),
        demand::edge(actual.lanes,tick.after,k,demand::Action::Receive,tick.observed),
        wire_port::query((p.base.memory)(actual.core),pending::query(k))==Some(k),
    ensures ({
        let out=ex::step(native(p),actual,tick);let diff=difference(p,s,k,tick.observed);
        &&& out.is_some() && out.unwrap().history.last().public==h::Event::Physical(h::Physical{ticket:k,cut:at,demand:requested,returned:r})
        &&& diff.is_none() ==> {
            let next=(driver(p).receive)(s,m::Event::Local);
            &&& next.problem.is_none() && next.core==out.unwrap().core && next.actor==out.unwrap().actor
            &&& full(next.history)==full(out.unwrap().history)
            &&& h::turn(lift(p.observer),next.history)==h::turn(lift(p.observer),out.unwrap().history)
            &&& (driver(p).vote)(next)==h::score(p.base.config,lift(p.observer),out.unwrap().history,false).0
        }
    }),
{
    let z=lift(p.observer);same_observer(p.observer,actual.history,s.history,p.base.config,false);
    let signal=h::turn(z,s.history).0.unwrap().1;let phys=h::Physical{ticket:k,cut:at,demand:requested,returned:r};
    let out=ex::step(native(p),actual,tick).unwrap();
    assert(h::physical(z,actual.history,actual.lanes,tick.after,tick.observed)==Some(h::row(signal,phys)));
    assert(out.history==actual.history.push(h::row(signal,phys)));
    let f=frame(s,k);let g=measure(p,s,k);
    if difference(p,s,k,tick.observed).is_none(){
        assert(raw_ready(p,s,k));assert(cut(s,k)==at && ask(s,k)==requested);
        match (g,r){
            (Geometry::Bytes(n),demand::RawRow::Bytes(b))=>{
                assert(b@==f.subrange(at as int,at as int+n));assert(exists|v:Vec<u8>|v@==f.subrange(at as int,at as int+n));
                payload(k,f,at,requested,n);
            },_=>{}
        }
        let copy=raw(k,f,at,requested,g);
        assert(copy.is_ok() && event(h::Event::Physical(copy->Ok_0))==event(h::Event::Physical(phys)));
        let next=(driver(p).receive)(s,m::Event::Local);
        assert(next.history==s.history.push(h::row(signal,copy->Ok_0)));
        extend(s.history,actual.history,h::row(signal,copy->Ok_0),h::row(signal,phys));
        same_observer(p.observer,next.history,out.history,p.base.config,false);
    }
}
pub proof fn rejected<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,e:m::Event,why:Problem)
    requires !stop(p,s),receive(p,s,e)==Err(why),
    ensures ({let n=(driver(p).receive)(s,e);n.problem==Some(why) && n.history==s.history && (driver(p).choose)(n).is_none() &&
        (driver(p).vote)(n)==p.rejected_vote}),
{}
pub proof fn provenance<T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,act:timed::Action<a::Command>,e:m::Event)
    requires !stop(p,s),h::turn(lift(p.observer),s.history).0.unwrap().2==h::Choice::Original(act),ex::separate(act,s.lanes.len()),
    ensures ({let n=(driver(p).receive)(s,e);let last=n.history.last();
        &&& n.bank==published(s.bank,e) && n.problem.is_none() && last.public is Application
        &&& match e{
            m::Event::Launched(j,h,_)=>n.bank[(j,1)]==h.first && n.bank[(j,2)]==h.second,
            m::Event::Sent(j,m::Direction::Request,f)=>n.bank[(j,3)]==f,
            m::Event::Sent(j,m::Direction::Response,f)=>n.bank[(j,4)]==f,_=>n.bank==s.bank}
    }),
{}
}
verus! {
pub proof fn completed<S:Raw,T,K,B,C,G>(p:Setup<T,K,B,C,G>,s:State<T,B,K,C,G>,actual:ex::State<S,T,B>,tick:ex::Tick<S,K,C>,k:Read,v:pending::Returned)
    requires !stop(p,s),full(actual.history)==full(s.history),s.actor==actual.actor,s.core==actual.core,
        h::turn(lift(p.observer),s.history).0.unwrap().2==h::Choice::Finish(k),tick.coin.0==s.tape[0].ordinary.0,
        tick.observed==demand::Observation::Complete(k,v),demand::edge(actual.lanes,tick.after,k,demand::Action::Finish,tick.observed),
        k.socket<s.lanes.len(),s.lanes[k.socket as int].ticket==k,k.budget>0,!s.lanes[k.socket as int].closed,
        wire_port::query((p.base.memory)(s.core),pending::query(k))==Some(k),
        s.bank.contains_key((k.socket as nat,k.phase)),s.bank[(k.socket as nat,k.phase)]==Some(actual.lanes[k.socket as int].frame()),
        k.offset<=frame(s,k).len()<=usize::MAX,s.lanes[k.socket as int].have==cap(k,frame(s,k)),
    ensures ({
        let out=ex::step(native(p),actual,tick);let n=(driver(p).receive)(s,m::Event::Local);
        &&& out.is_some() && n.problem.is_none() && n.lanes[k.socket as int].closed
        &&& n.actor==out.unwrap().actor && n.core==out.unwrap().core && full(n.history)==full(out.unwrap().history)
        &&& n.history.last().private==out.unwrap().history.last().private
    }),
{
    let z=lift(p.observer);same_observer(p.observer,actual.history,s.history,p.base.config,false);
    let f=frame(s,k);let c=cut(s,k);let l=s.lanes[k.socket as int];
    assert(k.socket<actual.lanes.len() && actual.lanes[k.socket as int].key()==k);
    let lane=&actual.lanes[k.socket as int];
    assert(crate::frame_backend::backed(k,f,v));
    let xs=f.subrange(k.offset as int,c as int);let rest=f.skip(k.offset as int);
    assert(xs =~= (if l.have<k.budget{rest}else{rest.take(k.budget as int)}));
    match v{pending::Returned::Data(b,_)=>{assert(b@==xs);},_=>{assert(false);}}
    assert(exists|w:Vec<u8>|w@==xs);
    let w=pending::Returned::Data(vector(xs).unwrap(),l.have<k.budget);
    assert(w.fits(k) && w.answer()==v.answer());
    let (b,signal,_)=h::turn(z,s.history).0.unwrap();
    let policy=a::policy(p.base.config,p.base.ports);
    let r=timed::returned(p.base.core,policy,s.core,s.actor,k,pending::Event::Complete(k,v),b,tick.coin.0,true);
    let out=ex::step(native(p),actual,tick).unwrap();let n=(driver(p).receive)(s,m::Event::Local);
    assert(out.history==actual.history.push(h::ordinary(signal,r.1,r.2)));
    assert(n.history==s.history.push(h::ordinary(signal,r.1,r.2)));
    extend(s.history,actual.history,h::ordinary(signal,r.1,r.2),h::ordinary(signal,r.1,r.2));
}
}
