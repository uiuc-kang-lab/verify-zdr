//! Launch-time public issue call and address-local buffering of reached offer frames.
use vstd::prelude::*;
use confined_boundary::{effects,offer};
use crate::{forward::PublicPort,network_ideal as net,routing as r,read,stopped,two};
use issued_outputs::AnswerView;
verus! {
pub type Command=(usize,[u8;32]);
pub type Reply=Option<(usize,usize,[u8;32],AnswerView)>;
pub type Frame=Option<Seq<u8>>;
pub type Rules=spec_fn(nat)->read::Rule;
pub open spec fn ask(m:net::Sim,n:net::Net,c:Seq<u8>)->Option<Command> {
    let socket=m.0.cursors.len();
    if n is Launch && socket<usize::MAX && exists|k:[u8;32]|k@==c {
        Some((socket as usize,choose|k:[u8;32]|k@==c))
    }else{None}
}
pub proof fn challenge(m:net::Sim,k:[u8;32])
    requires m.0.cursors.len()<usize::MAX,
    ensures ask(m,net::Net::Launch,k@)==Some((m.0.cursors.len() as usize,k)),
{
    assert(exists|x:[u8;32]|x@==k@);
    let x=choose|x:[u8;32]|x@==k@;assert(x =~= k);
}
pub open spec fn accepted(c:Option<Command>,out:Option<Reply>,rule:read::Rule)->Frame {
    match (c,out) {
        (Some((s,k)),Some(Some((t,_,echo,AnswerView::Ready(b))))) if s==t && k==echo && offer::valid(b)=>
            Some(stopped::cut(effects::frame(b),rule)),
        _=>None,
    }
}
// Fixed-size local slots permit constant-time selection by the public socket ordinal.
pub open spec fn width()->nat {16569}
pub open spec fn encode(f:Frame)->Seq<u8> {
    let b=f.unwrap_or(seq![]);let prefix=seq![if f.is_some(){1u8}else{0u8}]+offer::word_bytes(b.len() as u32)+b;
    prefix+Seq::new((width()-prefix.len()) as nat,|_:int|0u8)
}
pub open spec fn decode(entry:Seq<u8>)->Frame {
    if entry.len()==width() && entry[0]==1 {Some(entry.subrange(5,5+offer::word(entry,1)))}else{None}
}
pub open spec fn slot(mem:Seq<u8>,i:nat)->Frame {
    let start=(i*width()) as int;decode(mem.subrange(start,start+width()))
}
pub proof fn number(n:u32) ensures offer::word(offer::word_bytes(n),0)==n {
    assert(((n >> 24) as u8) as u32 * 16777216u32 + ((n >> 16) as u8) as u32 * 65536u32
        + ((n >> 8) as u8) as u32 * 256u32 + (n as u8) as u32==n) by(bit_vector);
}
pub proof fn coding(f:Frame)
    requires f.is_none() || f.unwrap().len()<=16564,
    ensures encode(f).len()==width(),decode(encode(f))==f,
{
    let b=f.unwrap_or(seq![]);number(b.len() as u32);
    let entry=encode(f);
    assert(offer::word(entry,1)==offer::word(offer::word_bytes(b.len() as u32),0));
    assert(entry.subrange(5,5+b.len() as int) =~= b);
}
pub proof fn append(mem:Seq<u8>,i:nat,f:Frame)
    requires mem.len()==i*width(),f.is_none() || f.unwrap().len()<=16564,
    ensures (mem+encode(f)).len()==(i+1)*width(),slot(mem+encode(f),i)==f,
        forall|j:nat|j<i ==> slot(mem+encode(f),j)==#[trigger] slot(mem,j),
{
    coding(f);assert((mem+encode(f)).subrange(mem.len() as int,(mem+encode(f)).len() as int) =~= encode(f));
    assert forall|j:nat|j<i implies slot(mem+encode(f),j)==#[trigger] slot(mem,j) by {
        let start=(j*width()) as int;
        assert((mem+encode(f)).subrange(start,start+width()) =~= mem.subrange(start,start+width()));
    }
}
pub open spec fn answer(m:net::Sim,q:r::Read)->r::Answer {
    let i=q.address as int;
    if q.budget==0 {r::Answer::ZeroBudget} else if i>=m.0.cursors.len(){r::Answer::MissingWorker}
    else if m.0.cursors[i].phase>=5 {r::Answer::Finished}
    else if m.0.cursors[i].phase!=0 {r::Answer::Absent}
    else {match slot(m.1,q.address) {
        None=>r::Answer::Absent,Some(b)=>{
            let rest=b.skip(m.0.cursors[i].offset as int);let end=rest.len()<q.budget;
            r::Answer::Bytes(if end{rest}else{rest.take(q.budget as int)},end)
        }
    }}
}
pub open spec fn generator<P:PublicPort<Command=Command,Reply=Reply>>(rules:Rules)->net::Generator<P> {
    net::Generator{ask:|m,n,c|ask(m,n,c),finish:|m:net::Sim,n,c,out|match n {
        net::Net::Launch=>{
            let f=accepted(ask(m,n,c),out,rules(m.0.cursors.len()));
            (m.1+encode(f),r::Answer::ZeroBudget)
        },
        net::Net::Read(q)=>(m.1,answer(m,q)),
    }}
}
pub proof fn launch<P:PublicPort<Command=Command,Reply=Reply>>(m:net::Sim,coins:Seq<u8>,out:Option<Reply>,rules:Rules)
    requires m.1.len()==m.0.cursors.len()*width(),
    ensures ({
        let i=m.0.cursors.len();let g=generator::<P>(rules);let n=net::Net::Launch;
        let f=accepted((g.ask)(m,n,coins),out,rules(i));let bytes=(g.finish)(m,n,coins,out).0;
        &&& bytes.len()==(i+1)*width() && slot(bytes,i)==f
        &&& forall|j:nat|j<i ==> slot(bytes,j)==#[trigger] slot(m.1,j)
    }),
{
    let n=net::Net::Launch;let cmd=ask(m,n,coins);let i=m.0.cursors.len();
    if let Some(Some((_,_,_,AnswerView::Ready(b))))=out {
        if offer::valid(b) {let w=effects::frame(b);read::bounded(rules(i),w,w.len());}
    }
    append(m.1,i,accepted(cmd,out,rules(i)));
}
pub proof fn read_slot<P:PublicPort<Command=Command,Reply=Reply>>(m:net::Sim,v:Seq<two::View>,q:r::Read,rules:Rules,c:Seq<u8>,out:Option<Reply>)
    requires v.len()==m.0.cursors.len(),q.budget==0 || q.address>=v.len() || ({
        let i=q.address as int; m.0.cursors[i].phase==0 && v[i].history.offer==slot(m.1,q.address)
    }),
    ensures ({
        let n=net::Net::Read(q);let g=generator::<P>(rules);let a=r::answer(v,m.0.cursors,q);
        &&& (g.ask)(m,n,c).is_none() && (g.finish)(m,n,c,out)==(m.1,a)
        &&& forall|j:int|0<=j<v.len() && j!=q.address ==> r::next(m.0.cursors,q,a)[j]==#[trigger] m.0.cursors[j]
    }),
{}

pub proof fn world_launch<P:PublicPort<Command=Command,Reply=Reply>,D:effects::Hash>(state:net::State<P>,
    idx:Seq<crate::addressed::Address>,rules:Rules,k:[u8;32],signal:Seq<u8>)
    requires state.1.0.cursors.len()<usize::MAX,state.1.1.len()==state.1.0.cursors.len()*width(),
    ensures ({
        let m=state.1;let i=m.0.cursors.len();let cmd=(i as usize,k);
        let (port,out)=P::transition(state.0.1,cmd);
        let (next,p,private)=net::world::<P,D>(idx,generator::<P>(rules))(state,signal,crate::schedule::Action::NextLaunch,((),k@));
        &&& next.0==(state.0.0,port) && private.len()==0 && p==crate::schedule::Public::Launched(i)
        &&& slot(next.1.1,i)==accepted(Some(cmd),Some(out),rules(i))
        &&& forall|j:nat|j<i ==> slot(next.1.1,j)==#[trigger] slot(m.1,j)
    }),
{
    let m=state.1;challenge(m,k);let cmd=(m.0.cursors.len() as usize,k);
    launch::<P>(m,k@,Some(P::transition(state.0.1,cmd).1),rules);
}
pub proof fn world_read<P:PublicPort<Command=Command,Reply=Reply>,D:effects::Hash>(state:net::State<P>,idx:Seq<crate::addressed::Address>,
    v:Seq<two::View>,q:r::Read,rules:Rules,coins:Seq<u8>,signal:Seq<u8>)
    requires v.len()==state.1.0.cursors.len(),q.budget==0 || q.address>=v.len() || ({
        let i=q.address as int;state.1.0.cursors[i].phase==0 && v[i].history.offer==slot(state.1.1,q.address)
    }),
    ensures ({
        let m=state.1;let (next,p,private)=net::world::<P,D>(idx,generator::<P>(rules))(state,signal,crate::schedule::Action::Read(q),((),coins));
        let a=r::answer(v,m.0.cursors,q);
        &&& next.0==state.0 && private.len()==0 && p==crate::schedule::Public::Read(q,a)
        &&& next.1.1==m.1 && next.1.0.cursors==r::next(m.0.cursors,q,a)
        &&& forall|j:int|0<=j<v.len() && j!=q.address ==> next.1.0.cursors[j]==#[trigger] m.0.cursors[j]
    }),
{read_slot::<P>(state.1,v,q,rules,coins,None);}
pub proof fn wrong_target(s:usize,t:usize,k:[u8;32],echo:[u8;32],id:usize,b:Seq<u8>,rule:read::Rule)
    requires s!=t || k!=echo,
    ensures accepted(Some((s,k)),Some(Some((t,id,echo,AnswerView::Ready(b)))),rule).is_none(),
{}

pub open spec fn aligned(m:net::Sim,v:Seq<two::View>)->bool {
    &&& v.len()==m.0.cursors.len() && m.1.len()==v.len()*width()
    &&& forall|j:int|0<=j<v.len() ==> #[trigger] v[j].history.offer==slot(m.1,j as nat)
}
pub proof fn initial()
    ensures aligned((crate::ideal::empty(),seq![]),Seq::<two::View>::empty()),
{}
pub proof fn source_offer(s:usize,id:usize,k:[u8;32],p:stopped::Policy,key:[u8;32],out:AnswerView)
    requires match out {AnswerView::Ready(b)=>offer::valid(b) && (p.offer)(key)==Some(b),
        AnswerView::Quiet|AnswerView::Refused=>(p.offer)(key).is_none(),_=>false},
    ensures accepted(Some((s,k)),Some(Some((s,id,k,out))),p.offer_read)==stopped::offered(p,key).offer,
{match out {AnswerView::Ready(_)=>{},_=>{}}}
pub proof fn enroll<P:PublicPort<Command=Command,Reply=Reply>,D:effects::Hash>(state:net::State<P>,
    idx:Seq<crate::addressed::Address>,rules:Rules,k:[u8;32],signal:Seq<u8>,v:Seq<two::View>,new:two::View)
    requires aligned(state.1,v),v.len()<usize::MAX,
        new.history.offer==accepted(Some((v.len() as usize,k)),Some(P::transition(state.0.1,(v.len() as usize,k)).1),rules(v.len())),
    ensures aligned(net::world::<P,D>(idx,generator::<P>(rules))(state,signal,crate::schedule::Action::NextLaunch,((),k@)).0.1,v.push(new)),
{
    world_launch::<P,D>(state,idx,rules,k,signal);
    let i=v.len();let cmd=(i as usize,k);let gen=generator::<P>(rules);
    let out=P::transition(state.0.1,cmd).1;
    launch::<P>(state.1,k@,Some(out),rules);
    let m=net::world::<P,D>(idx,gen)(state,signal,crate::schedule::Action::NextLaunch,((),k@)).0.1;
    challenge(state.1,k);
    assert(m.1==(gen.finish)(state.1,net::Net::Launch,k@,Some(out)).0);
    assert(m.1.len()==(i+1)*width());
    assert(m.0.cursors.len()==i+1);
    assert forall|j:int|0<=j<v.push(new).len() implies #[trigger] v.push(new)[j].history.offer==slot(m.1,j as nat) by {
        if j<i {assert(v.push(new)[j]==v[j]);assert(slot(m.1,j as nat)==slot(state.1.1,j as nat));}
    }
}
pub proof fn fragment<P:PublicPort<Command=Command,Reply=Reply>,D:effects::Hash>(state:net::State<P>,
    idx:Seq<crate::addressed::Address>,rules:Rules,coins:Seq<u8>,signal:Seq<u8>,v:Seq<two::View>,q:r::Read)
    requires aligned(state.1,v),q.budget==0 || q.address>=v.len() || state.1.0.cursors[q.address as int].phase==0,
    ensures ({
        let (next,p,private)=net::world::<P,D>(idx,generator::<P>(rules))(state,signal,crate::schedule::Action::Read(q),((),coins));
        &&& aligned(next.1,v) && p==crate::schedule::Public::Read(q,r::answer(v,state.1.0.cursors,q)) && private.len()==0
    }),
{
    if q.address<v.len(){assert(v[q.address as int].history.offer==slot(state.1.1,q.address));}
    world_read::<P,D>(state,idx,v,q,rules,coins,signal);
    let a=r::answer(v,state.1.0.cursors,q);
    match a {r::Answer::Bytes(..)|r::Answer::Absent=>{assert(q.address<v.len());},_=>{}}
}
}
