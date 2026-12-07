//! An adaptive host reads one addressed handshake fragment at a time.
use vstd::prelude::*;
use confined_boundary::effects;
use roster::{duplex::Frame,first,noise,odh_traffic as o,product::rows as row,routing as r,second_mix as sm,
    selected::Send,stopped as st,support,traffic,two,workers as w};
use crate::{hybrid as h,machine as m,normalized,prices,tester};
verus! {
pub type Input=(tester::Worker,nat);
pub open spec fn column(h:st::History,p:nat)->Frame{if p==0{h.offer}else if p==1{h.first}else{h.second}}
// Evaluate just the requested phase. A first-flight read has no second-flight DH or write.
pub open spec fn generated<P:noise::Primitives>(src:Input,phase:nat)->Frame{
    let (w,j)=src;let a=w.start;let i=row::context(a.law,j);let u=row::key(a.law,j);let n=a.law.setup(u).public().names;
    let p=(w.policy)(i);let offer=st::offered(p,n.1);
    if phase==0{offer.offer}else if !st::accept(p,n.1,offer){None}else{
        let x=(a.callers)(i);let v=first::honest(a.law,u);let one=o::packet::<P>(x,n,v.1);let f=st::first_read(p,offer,one);
        if phase==1{f.first}else if f.first!=Some(effects::frame(one)){None}else{
            let z=o::flight::<P>(a.law.group,x,n,v.1);let pair=sm::derive(sm::mac::<P>(),v.0,z.input);
            let two=sm::flight::<P>(z.public,z.prior,pair);st::second_read(p,f,two).second
        }
    }
}
pub proof fn slots<P:noise::Primitives>(s:Input,p:nat,bit:bool)
    ensures generated::<P>(s,p)==column(tester::channel::<P>(s.0,s.1,bit).state.history,p),
        generated::<P>(s,p)==column(w::view::<P>(h::carrier(s.0),seq![],s.1,false).history,p),
{
    let (w,j)=s;let a=w.start;let i=row::context(a.law,j);let u=row::key(a.law,j);let n=a.law.setup(u).public().names;
    let pol=(w.policy)(i);let offer=st::offered(pol,n.1);
    if st::accept(pol,n.1,offer){let x=(a.callers)(i);let v=first::honest(a.law,u);let one=o::packet::<P>(x,n,v.1);
        let f=st::first_read(pol,offer,one);
        if f.first==Some(effects::frame(one)){let z=o::flight::<P>(a.law.group,x,n,v.1);let pair=sm::derive(sm::mac::<P>(),v.0,z.input);
            let two=sm::flight::<P>(z.public,z.prior,pair);if st::second_read(pol,f,two).second==Some(effects::frame(two)){}}
    }
}
pub enum Action{Start(nat),Read(r::Read),Submit(nat,m::Direction,Option<Send>)}
pub enum Reply{Started,Read(r::Answer),Sent(Frame),Denied}
pub type Log=Seq<(Action,Reply)>;
pub struct Host{pub choose:spec_fn(Log)->Option<Action>,pub vote:spec_fn(Log)->bool}
pub struct Public{pub log:Log,pub cursors:Map<nat,r::Cursor>,pub sent:Map<nat,nat>}
pub open spec fn initial()->Public{Public{log:seq![],cursors:Map::empty(),sent:Map::empty()}}
pub open spec fn answer(at:r::Cursor,q:r::Read,bytes:Frame)->r::Answer{
    if q.budget==0{r::Answer::ZeroBudget}else if at.phase>=3{r::Answer::Finished}else{
        match bytes{None=>r::Answer::Absent,Some(b)=>{let rest=b.skip(at.offset as int);
            let short=rest.len()<q.budget;r::Answer::Bytes(if short{rest}else{rest.take(q.budget as int)},short)}}
    }
}
pub open spec fn read(u:Public,q:r::Read,lookup:spec_fn(nat,nat)->Frame)->Reply{
    Reply::Read(if q.budget==0{r::Answer::ZeroBudget}else if !u.cursors.contains_key(q.address){r::Answer::MissingWorker}
        else{let at=u.cursors[q.address];if at.phase>=3{r::Answer::Finished}else{answer(at,q,lookup(q.address,at.phase))}})
}
pub open spec fn next(u:Public,act:Action,reply:Reply)->Public{
    let log=u.log.push((act,reply));
    match (act,reply){
        (Action::Start(i),Reply::Started)=>Public{log,cursors:u.cursors.insert(i,r::origin()),sent:u.sent.insert(i,0)},
        (Action::Read(q),Reply::Read(a)) if u.cursors.contains_key(q.address)=>{
            let zero=r::Read{address:0,budget:q.budget};let c=r::next(seq![u.cursors[q.address]],zero,a);
            Public{log,cursors:u.cursors.insert(q.address,c[0]),..u}
        },
        (Action::Submit(i,_,_),Reply::Sent(_))=>Public{log,sent:u.sent.insert(i,u.sent[i]+1),..u},
        _=>Public{log,..u},
    }
}
pub open spec fn ready(u:Public,i:nat,d:m::Direction)->bool{
    u.cursors.contains_key(i) && u.cursors[i].phase>=3 && u.sent.contains_key(i)
        && u.sent[i]==(if d is Request{0nat}else{1nat})
}
pub open spec fn direct<P:noise::Primitives>(sources:Seq<Input>,bit:bool,u:Public,act:Action)->Reply{
    match act{
        Action::Start(i)=>if i<sources.len() && !u.cursors.contains_key(i){Reply::Started}else{Reply::Denied},
        Action::Read(q)=>read(u,q,|i:nat,p:nat|generated::<P>(sources[i as int],p)),
        Action::Submit(i,d,op)=>if i<sources.len() && ready(u,i,d){
            let src=sources[i as int];let c=tester::channel::<P>(src.0,src.1,bit);
            if c.state.keys.is_some(){Reply::Sent(m::seal(c,d,op))}else{Reply::Denied}
        }else{Reply::Denied},
    }
}
pub open spec fn play<P:noise::Primitives>(ss:Seq<Input>,bit:bool,host:Host,u:Public,fuel:nat)->Public decreases fuel{
    if fuel==0{u}else{match (host.choose)(u.log){None=>u,Some(act)=>play::<P>(ss,bit,host,next(u,act,direct::<P>(ss,bit,u,act)),(fuel-1) as nat)}}
}
pub struct Held{pub shown:Public,pub hidden:Map<nat,st::History>}
pub open spec fn empty()->Held{Held{shown:initial(),hidden:Map::empty()}}
pub open spec fn command(u:Public,a:Action)->m::Command{
    match a{Action::Start(i)=>m::Command::Launch(i),Action::Submit(i,d,op) if ready(u,i,d)=>m::Command::Submit(i,d,op),_=>m::Command::Local}
}
pub open spec fn receive(s:Held,act:Action,e:m::Event)->Held{
    let ans=match (act,e){
        (Action::Start(_),m::Event::Launched(..))=>Reply::Started,
        (Action::Read(q),m::Event::Local)=>read(s.shown,q,|i:nat,p:nat|column(s.hidden[i],p)),
        (Action::Submit(..),m::Event::Sent(_,_,f))=>Reply::Sent(f),
        _=>Reply::Denied};
    let hidden=match e{m::Event::Launched(i,h,_)=>s.hidden.insert(i,h),_=>s.hidden};
    Held{shown:next(s.shown,act,ans),hidden}
}
pub open spec fn driver(host:Host)->m::Driver<Held>{
    m::Driver{choose:|s:Held|match (host.choose)(s.shown.log){None=>None,Some(a)=>Some(command(s.shown,a))},
        receive:|s:Held,e:m::Event|receive(s,(host.choose)(s.shown.log).unwrap(),e),vote:|s:Held|(host.vote)(s.shown.log)}
}
pub open spec fn channels<P:noise::Primitives>(ss:Seq<Input>,bit:bool)->Seq<m::Channel>{
    ss.map(|_:int,src:Input|tester::channel::<P>(src.0,src.1,bit))
}
pub open spec fn phase(c:m::Channel,started:bool,n:nat)->m::Phase{
    if !started{m::Phase::Waiting}else if c.state.keys.is_none() || n>=2{m::Phase::Ended}
    else if n==0{m::Phase::Request}else{m::Phase::Response}
}
pub open spec fn aligned(s:m::State<Held>,cs:Seq<m::Channel>)->bool{
    let u=s.local.shown;
    &&& s.local.hidden.dom()==u.cursors.dom() && u.sent.dom()==u.cursors.dom() && s.phases.len()==cs.len()
    &&& forall|i:nat|#[trigger] u.cursors.contains_key(i) ==> i<cs.len() && s.local.hidden[i]==cs[i as int].state.history
    &&& forall|j:int|0<=j<cs.len() ==> #[trigger] s.phases[j]==phase(cs[j],u.cursors.contains_key(j as nat),u.sent[j as nat])
}
pub proof fn one<P:noise::Primitives>(ss:Seq<Input>,bit:bool,host:Host,s:m::State<Held>,act:Action)
    requires aligned(s,channels::<P>(ss,bit)),(host.choose)(s.local.shown.log)==Some(act),
    ensures ({let cs=channels::<P>(ss,bit);let u=s.local.shown;let t=m::step(cs,driver(host),s,command(u,act));
        &&& t.local.shown==next(u,act,direct::<P>(ss,bit,u,act)) && aligned(t,cs)}),
{
    let cs=channels::<P>(ss,bit);let u=s.local.shown;let t=m::step(cs,driver(host),s,command(u,act));
    match act{
        Action::Start(i)=>{if i<ss.len(){assert(s.phases[i as int]==phase(cs[i as int],u.cursors.contains_key(i),u.sent[i]));}},
        Action::Submit(i,d,_)=>{if i<ss.len(){assert(s.phases[i as int]==phase(cs[i as int],u.cursors.contains_key(i),u.sent[i]));}},
        Action::Read(q)=>{if u.cursors.contains_key(q.address){let i=q.address;let p=u.cursors[i].phase;slots::<P>(ss[i as int],p,bit);
            assert(cs[i as int]==tester::channel::<P>(ss[i as int].0,ss[i as int].1,bit));}},
    }
    assert(t.local.shown==next(u,act,direct::<P>(ss,bit,u,act)));
    assert(t.local.hidden.dom() =~= t.local.shown.cursors.dom());
    assert(t.local.shown.sent.dom() =~= t.local.shown.cursors.dom());
    assert forall|i:nat|#[trigger] t.local.shown.cursors.contains_key(i) implies i<cs.len() && t.local.hidden[i]==cs[i as int].state.history by{
        if u.cursors.contains_key(i){assert(s.local.hidden[i]==cs[i as int].state.history);}
        match act{Action::Start(j)=>{if i==j{}},_=>{}}
    }
    assert forall|j:int|0<=j<cs.len() implies #[trigger] t.phases[j]==phase(cs[j],t.local.shown.cursors.contains_key(j as nat),t.local.shown.sent[j as nat]) by{
        assert(s.phases[j]==phase(cs[j],u.cursors.contains_key(j as nat),u.sent[j as nat]));
        match act{Action::Start(i)=>{if j==i{}},Action::Submit(i,d,_)=>{if j==i{if d is Request{ } else { }}},_=>{}}
    }
}
pub proof fn faithful<P:noise::Primitives>(ss:Seq<Input>,bit:bool,host:Host,s:m::State<Held>,fuel:nat)
    requires aligned(s,channels::<P>(ss,bit)),
    ensures m::run(channels::<P>(ss,bit),driver(host),s,fuel).shown==play::<P>(ss,bit,host,s.local.shown,fuel),
    decreases fuel,
{
    if fuel>0{if let Some(a)=(host.choose)(s.local.shown.log){
        one::<P>(ss,bit,host,s,a);
        faithful::<P>(ss,bit,host,m::step(channels::<P>(ss,bit),driver(host),s,command(s.local.shown,a)),(fuel-1) as nat);
    }}
}
pub open spec fn sources(s:h::Roster,u:w::Rows)->Seq<Input> decreases s.len(){
    if s.len()==0{seq![]}else{sources(s.drop_last(),u.drop_last()).push((s.last(),u.last()))}
}
proof fn projected<P:noise::Primitives>(s:h::Roster,u:w::Rows,bit:bool)
    ensures channels::<P>(sources(s,u),bit)==h::channels::<P>(s,u,bit),sources(s,u).len()==s.len(),decreases s.len(),
{
    if s.len()>0{projected::<P>(s.drop_last(),u.drop_last(),bit);}
    assert(channels::<P>(sources(s,u),bit) =~= h::channels::<P>(s,u,bit)) by{
        assert forall|j:int|0<=j<s.len() implies #[trigger] channels::<P>(sources(s,u),bit)[j]==h::channels::<P>(s,u,bit)[j] by{
            if j<s.len()-1{assert(sources(s,u)[j]==sources(s.drop_last(),u.drop_last())[j]);}
        }
    }
}
pub open spec fn score<P:noise::Primitives>(s:h::Roster,host:Host,fuel:nat,bit:bool)->nat{
    w::integrate(h::laws(s),|u:w::Rows|w::value((host.vote)(play::<P>(sources(s,u),bit,host,initial(),fuel).log)))
}
pub proof fn comparison<P:noise::Primitives>(s:h::Roster,host:Host,fuel:nat,d:nat,caps:Seq<nat>)
    requires d>0,two::scale()>0,h::valid::<P,_>(s,seq![],driver(host),empty(),fuel),normalized::priced::<P,_>(s,seq![],driver(host),empty(),fuel,d,caps),
    ensures d*traffic::dist(score::<P>(s,host,fuel,true),score::<P>(s,host,fuel,false))<=support::mass(h::laws(s))*prices::total(caps),
{
    normalized::comparison::<P,_>(s,driver(host),empty(),fuel,d,caps);
    assert forall|bit:bool|#[trigger] score::<P>(s,host,fuel,bit)==h::score::<P,_>(s,seq![],driver(host),empty(),fuel,bit) by{
        let f=|u:w::Rows|w::value((host.vote)(play::<P>(sources(s,u),bit,host,initial(),fuel).log));
        let g=|u:w::Rows|h::vote(h::channels::<P>(s,u,bit)+seq![],driver(host),empty(),fuel);
        assert(f =~= g) by{assert forall|u:w::Rows|#[trigger] f(u)==g(u) by{
            projected::<P>(s,u,bit);let cs=h::channels::<P>(s,u,bit);assert(cs+seq![] =~= cs);
            let start=m::initial(empty(),cs.len());assert(aligned(start,cs));faithful::<P>(sources(s,u),bit,host,start,fuel);
        }}
    }
}
}
