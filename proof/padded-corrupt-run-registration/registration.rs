//! Provision a one-use ordinary corrupt responder-read capability before the mixed trial.
use vstd::prelude::*;
use confined_boundary::noise_nk::{Channel,Primitives};
#[cfg(verus_keep_ghost)]
use confined_boundary::{composition::Transport,handshake::Endpoint};
use crate::{actors as a,addressed::Address,ideal,joint as g,mixed as m,observer,peer as p,schedule,timed as t};
verus! {
pub type Step=spec_fn(m::Bytes,m::Bytes,Option<m::Bytes>,m::History)->m::Move;
pub open spec fn armed(k:m::Bytes,state:m::Bytes)->m::Bytes{seq![1u8]+k+state}
pub open spec fn spent(state:m::Bytes)->m::Bytes{seq![0u8]+state}
pub open spec fn ready(x:m::Bytes)->bool{x.len()>=33 && x[0]==1}
pub open spec fn once<P:Primitives>(profile:p::Profile,who:nat,id:m::Bytes,cap:u32,step:Step)->m::Party{
    let ordinary=p::ordinary::<P>(profile,who,id,cap,step);
    m::Party{input:id,authorize:|x:m::Bytes,i:m::Bytes,h:m::History|
        if ready(x){(ordinary.authorize)(x.skip(1),i,h)}else{(None,seq![m::Op::Local])},
        step:|x:m::Bytes,i:m::Bytes,r:Option<m::Bytes>,h:m::History|{
            let act=step(if ready(x){x.skip(33)}else{x.skip(1)},i,r,h);
            m::Move{next:spent(act.next),..act}
        }}
}
pub open spec fn bind<P:Primitives>(base:a::Config,seat:p::Seat<P>,profile:p::Profile,id:m::Bytes,cap:u32,step:Step)->a::Config{
    let who=seat.owner();let context=base.parties;
    a::Config{parties:m::Context{
        initial:context.initial.insert(who,armed(seat.channel().receive_key(),context.initial[who])),
        corrupt:context.corrupt.insert(who,once::<P>(profile,who,id,cap,step)),..context},
        encode:|h:Seq<a::Event>,cmd:a::Command|if cmd.id==who{p::history(h,cmd)}else{(base.encode)(h,cmd)},..base}
}
pub struct Enrollment<P:Primitives>{
    seat:p::Seat<P>,id:[u8;8],cap:u32,profile:p::Profile,base:Ghost<a::Config>,step:Ghost<Step>,
}
impl<P:Primitives> Enrollment<P>{
    pub closed spec fn seat(&self)->p::Seat<P>{self.seat}
    pub closed spec fn owner(&self)->nat{self.seat.owner()}
    pub closed spec fn request(&self)->m::Bytes{self.id@}
    pub closed spec fn origin(&self)->a::Config{self.base@}
    pub closed spec fn algorithm(&self)->Step{self.step@}
    pub closed spec fn config(&self)->a::Config{bind(self.base@,self.seat,self.profile,self.id@,self.cap,self.step@)}
    pub closed spec fn eligible(&self)->bool{
        self.seat.channel().receive_key().len()==32 && self.base@.parties.initial.contains_key(self.owner()) &&
            self.base@.parties.corrupt.contains_key(self.owner())
    }
}
// Reserve the roster entry, callback and request before the provisioner hands over the channel.
pub struct Reservation {
    pub who:usize,pub id:[u8;8],pub cap:u32,pub profile:p::Profile,pub base:Ghost<a::Config>,pub step:Ghost<Step>,
}
pub open spec fn requested<P:Primitives>(plan:Reservation,ch:Channel<P>)->bool{
    let sent=ch.sent();let raw=sent.last();
    let offset=if plan.profile is Legacy{0int}else{4int};
    &&& sent.len()==1 && raw.len()>=offset+9 && raw[offset]==1
    &&& raw.subrange(offset+1,offset+9)==plan.id@
}
pub fn provision<P:Primitives>(plan:Reservation,ch:Channel<P>)->(r:Enrollment<P>)
    requires ch.endpoint()==Endpoint::Client,!ch.failed(),!ch.receive_used(),ch.send_used(),ch.receive_key().len()==32,
        requested(plan,ch),plan.base@.parties.initial.contains_key(plan.who as nat),plan.base@.parties.corrupt.contains_key(plan.who as nat),
    ensures r.eligible() && r.owner()==plan.who && r.seat().channel()==ch && r.request()==plan.id@ &&
        requested(plan,r.seat().channel()) && r.origin()==plan.base@ && r.algorithm()==plan.step@ &&
        r.config()==bind(plan.base@,r.seat(),plan.profile,plan.id@,plan.cap,plan.step@),
{
    Enrollment{seat:p::enroll(plan.who,ch),id:plan.id,cap:plan.cap,profile:plan.profile,base:plan.base,step:plan.step}
}
pub proof fn registered<P:Primitives>(r:Enrollment<P>,program:m::Program,idx:Seq<Address>)
    requires r.eligible(),a::registered(r.origin(),program,idx),
    ensures a::registered(r.config(),program,idx),r.config().recipients==r.origin().recipients,
        a::initial(r.config()).saved==r.origin().parties.initial.insert(r.owner(),
            armed(r.seat().channel().receive_key(),r.origin().parties.initial[r.owner()])),
        r.config().parties.corrupt.dom()==r.origin().parties.corrupt.dom(),
        forall|j:nat|j!=r.owner() && r.origin().parties.corrupt.contains_key(j) ==>
            #[trigger] r.config().parties.corrupt[j]==r.origin().parties.corrupt[j],
{
    assert(r.config().parties.corrupt.dom() =~= r.origin().parties.corrupt.dom());
    assert(r.config().parties.initial.dom() =~= r.origin().parties.initial.dom());
}
pub open spec fn waiting<P:Primitives>(r:Enrollment<P>,s:a::Local)->bool{
    s.saved.contains_key(r.owner()) && s.saved[r.owner()]==a::initial(r.config()).saved[r.owner()] && a::mail(s,r.owner()).len()==0
}
// The prior pointwise checker validates the same frame on this retained channel.
pub fn first<P:Primitives>(r:Enrollment<P>,frame:&[u8],scratch:&mut[u8],dest:&mut[u8],Ghost(local):Ghost<a::Local>)->(out:Option<usize>)
    requires r.eligible(),waiting(r,local),
    ensures out matches Some(n) ==> {
        let who=r.owner();let c=r.config();let cmd=a::Command{id:who,data:frame@.skip(4)};
        let h=(c.encode)(local.seen,cmd);let step=r.algorithm();let own=r.origin().parties.initial[who];
        let act=step(own,r.request(),Some(final(dest)@.take(n as int)),h);let result=a::invoke(c,local,cmd);
        &&& n<=final(dest).len() && result.1==a::Output::Ran(cmd,act.out)
        &&& (c.parties.corrupt[who].authorize)(local.saved[who],r.request(),h).0==Some(final(dest)@.take(n as int))
        &&& result.0.saved==local.saved.insert(who,spent(act.next)) && result.0.inbox==local.inbox
    },
{
    let ghost who=r.owner();let ghost cmd=a::Command{id:who,data:frame@.skip(4)};
    let ghost k=r.seat().channel().receive_key();let ghost own=r.origin().parties.initial[who];let ghost x=armed(k,own);
    proof{
        assert(x[0]==1);assert(x.skip(1) =~= k+own);assert(x.skip(33) =~= own);
        assert((k+own).take(32) =~= k);assert((k+own).skip(32) =~= own);
        assert(p::history(local.seen,cmd).last()==m::Public::Corrupt(who,cmd.data));
    }
    match r.profile{
        p::Profile::Legacy=>{
            if frame.len()<4 || confined_boundary::offer::read_word(frame,0) as usize!=frame.len()-4{return None;}
            p::legacy(r.seat,&frame[4..],&r.id,r.cap,dest)
        },
        p::Profile::Padded=>p::padded(r.seat,frame,&r.id,r.cap,scratch,dest)
    }
}
pub proof fn retired<P:Primitives>(r:Enrollment<P>,s:a::Local,state:m::Bytes,cmd:a::Command)
    requires r.eligible(),cmd.id==r.owner(),s.saved.contains_key(cmd.id),s.saved[cmd.id]==spent(state),a::mail(s,cmd.id).len()==0,
    ensures {
        let c=r.config();let h=(c.encode)(s.seen,cmd);let act=(r.algorithm())(state,r.request(),None,h);
        let result=a::invoke(c,s,cmd); result.1==a::Output::Ran(cmd,act.out) && result.0.saved==s.saved.insert(cmd.id,spent(act.next))
    },
{
    assert(spent(state)[0]==0);assert(spent(state).skip(1) =~= state);
}
pub proof fn other<P:Primitives>(r:Enrollment<P>,s:a::Local,cmd:a::Command)
    requires cmd.id!=r.owner(),
    ensures a::invoke(r.config(),s,cmd)==a::invoke(r.origin(),s,cmd),
{}
pub open spec fn untouched(c:a::Config,who:nat,row:g::Round<a::Event>)->bool{
    &&& match row.public{t::Visible::Extra(out)=>a::command(out).id!=who,_=>true}
    &&& forall|i:int|0<=i<row.private.len() ==> {
        let address=(#[trigger] row.private[i]).address;
        !c.recipients.contains_key(address) || c.recipients[address]!=who
    }
}
proof fn unposted(c:a::Config,s:a::Local,who:nat,items:Seq<g::PrivateReply>)
    requires forall|i:int|0<=i<items.len() ==> {let v=(#[trigger] items[i]).address;!c.recipients.contains_key(v) || c.recipients[v]!=who},
    ensures a::mail(a::post(c,s,items),who)==a::mail(s,who),a::post(c,s,items).saved==s.saved,
    decreases items.len(),
{if items.len()>0{let last=items.last();assert(last==items[items.len()-1]);unposted(c,s,who,items.drop_last());}}
pub proof fn prefix<P:Primitives>(r:Enrollment<P>,h:a::Full)
    requires r.eligible(),forall|i:int|0<=i<h.len() ==> untouched(r.config(),r.owner(),#[trigger] h[i]),
    ensures waiting(r,a::replay(r.config(),h)),
    decreases h.len(),
{
    let c=r.config();let who=r.owner();
    if h.len()>0{
        let row=h.last();assert(row==h[h.len()-1]);prefix(r,h.drop_last());
        let before=a::replay(c,h.drop_last());let after=match row.public{
            t::Visible::Extra(out)=>a::invoke(c,before,a::command(out)).0,_=>before};
        unposted(c,after,who,row.private);
    }
}
pub proof fn round<P:Primitives,S,K,B,C>(r:Enrollment<P>,ports:a::Ports<B,C>,core:g::World<S,K,schedule::Public,g::Bytes,schedule::Action>,
    mem:spec_fn(S)->ideal::Memory,physical:bool,core_state:S,backend:B,local:a::Local,signal:g::Bytes,cmd:a::Command,coin:(K,C))
    ensures {
        let config=r.config();let policy=a::policy(config,ports);
        let result=a::invoke(config,local,cmd);
        let out=t::lift(core,mem,policy,physical)((core_state,(backend,local)),signal,t::Action::Extra(cmd),coin);
        &&& out.1==t::Visible::Extra(result.1) && out.2==seq![]
        &&& out.0.0==core_state && out.0.1.1==a::observe(result.0,out.1) && out.0.1.1.saved==result.0.saved
    },
{}
pub proof fn run<P:Primitives,S,K,B,C>(r:Enrollment<P>,ports:a::Ports<B,C>,core:g::World<S,K,schedule::Public,g::Bytes,schedule::Action>,
    mem:spec_fn(S)->ideal::Memory,physical:bool,z:a::Observer,quota:nat,core_state:S,backend:B,tape:Seq<(K,C)>)
    ensures {
        let c=r.config();let z0=a::protocol(c,z);let initial=(core_state,(backend,a::initial(c)));
        let world=t::lift(core,mem,a::policy(c,ports),physical);let env=t::environment(z0,quota);
        let out=observer::end(world,env,z0.host,initial,seq![],tape);
        &&& out.1==g::run(world,env,z0.host,initial,seq![],tape) && out.0.1.1==a::replay(c,out.1)
        &&& (z0.test)(out.1)==(z.vote)(out.1,out.0.1.1.saved,out.0.1.1.inbox).0
    },
{observer::live_state(r.config(),ports,core,mem,physical,t::environment(a::protocol(r.config(),z),quota),z.host,
    (core_state,(backend,a::initial(r.config()))),seq![],tape);}
}
