//! Reach a designation, start its actual Noise client, and deliver its callback from the reached rich state.
use vstd::prelude::*;
use confined_boundary::{noise_nk::Primitives,composition::Transport,handshake::Endpoint,packet_game,policy};
use crate::{actors as a,addressed::Address,designation as d,joint as g,mixed as mix,owned_noise as nk,
    owned_operations as op,peer,registration as reg,timed,interleaved as i};
verus! {
pub type Bytes=Seq<u8>;
pub trait Cut {spec fn public(&self)->d::Trace<Bytes,Bytes>;}
pub trait Host<H:Cut>{
    spec fn strategy(&self)->d::Policy<Bytes,Bytes>;
    fn designate(&self,h:&H)->(r:Option<(usize,bool)>)
        ensures match r {Some((i,k))=>(self.strategy().choose)(h.public())==Some(d::Action::Designate(i as nat,if k{d::Role::Corrupt}else{d::Role::Honest})),
            None=>match (self.strategy().choose)(h.public()){Some(d::Action::Designate(i,_))=>i>usize::MAX,_=>true}};
    fn initial(&self,h:&H,i:usize,seed:&[u8])->(s:Vec<u8>)
        ensures s@==(self.strategy().start)(i as nat,seed@,h.public());
}
pub struct Seed<P:Primitives>{pub address:Address,pub coins:Vec<u8>,pub initiator:P}
pub struct Bank<P:Primitives>{slots:Vec<Option<Seed<P>>>}
impl<P:Primitives> Bank<P>{
    pub closed spec fn seats(&self)->Seq<Option<Seed<P>>>{self.slots@}
    pub fn new(slots:Vec<Option<Seed<P>>>)->(book:Self)
        ensures book.seats()==slots@,
    {Self{slots}}
}
pub struct Grant<P:Primitives>{i:usize,seed:Seed<P>}
impl<P:Primitives> Grant<P>{
    pub closed spec fn owner(&self)->nat{self.i as nat}
    pub closed spec fn selected(&self)->Seed<P>{self.seed}
}
pub enum Choice<P:Primitives>{Honest(Address),Corrupt(Grant<P>)}
pub fn commit<P:Primitives,H:Cut,E:Host<H>>(book:&mut Bank<P>,h:&H,host:&E,
    state:&mut Ghost<d::State<Bytes,Bytes>>,Ghost(coins):Ghost<Seq<Bytes>>)->(out:Option<Choice<P>>)
    requires old(state)@.public==h.public(),old(book).seats().len()==coins.len(),
        forall|j:int|0<=j<coins.len() && (#[trigger] old(book).seats()[j]).is_some()==>
            !old(state)@.role.contains_key(j as nat) && old(book).seats()[j].unwrap().address.socket==j &&
            old(book).seats()[j].unwrap().coins@==coins[j],
    ensures out.is_some()==(match (host.strategy().choose)(h.public()){
            Some(d::Action::Designate(i,_))=>i<old(book).seats().len() && old(book).seats()[i as int].is_some(),_=>false}),
        out.is_none() ==> final(book).seats()==old(book).seats() && final(state)@==old(state)@,
        out matches Some(c) ==> ({
            let i=match c{Choice::Honest(addr)=>addr.socket as nat,Choice::Corrupt(grant)=>grant.owner()};
            let r=if c is Honest{d::Role::Honest}else{d::Role::Corrupt};let a=d::Action::Designate(i,r);
            &&& (host.strategy().choose)(h.public())==Some(a) && !old(state)@.role.contains_key(i)
            &&& final(state)@==d::accept(coins,host.strategy(),old(state)@,a,crate::machine::Event::Local)
            &&& final(book).seats()==old(book).seats().update(i as int,None)
            &&& old(book).seats()[i as int].is_some() && i<coins.len()
            &&& match c{Choice::Corrupt(g)=>g.selected()==old(book).seats()[i as int].unwrap() && g.selected().coins@==coins[i as int],
                Choice::Honest(addr)=>addr==old(book).seats()[i as int].unwrap().address}
        }),
{
    let(i,k)=host.designate(h)?;if i>=book.slots.len(){return None;}
    if book.slots[i].is_none(){return None;}
    let seed=book.slots[i].take().unwrap();
    proof{let role=if k{d::Role::Corrupt}else{d::Role::Honest};let a=d::Action::Designate(i as nat,role);
        d::commitment(coins,host.strategy(),state@,i as nat,role);
        *state=Ghost(d::accept(coins,host.strategy(),state@,a,crate::machine::Event::Local));}
    if k{Some(Choice::Corrupt(Grant{i,seed}))}else{Some(Choice::Honest(seed.address))}
}
pub struct Started<P:Primitives>{i:usize,address:Address,handshake:nk::Initiator<P>,own:Vec<u8>}
impl<P:Primitives> Started<P>{
    pub closed spec fn owner(&self)->nat{self.i as nat}
    pub closed spec fn addr(&self)->Address{self.address}
    pub closed spec fn noise(&self)->nk::Initiator<P>{self.handshake}
    pub closed spec fn local(&self)->Bytes{self.own@}
}
pub fn start<P:Primitives,H:Cut,E:Host<H>>(g:Grant<P>,h:&H,host:&E,
    state:&mut Ghost<d::State<Bytes,Bytes>>,Ghost(coins):Ghost<Seq<Bytes>>,key:&[u8;32],binding:&[u8;32],first:&mut[u8;48])->(out:Option<Started<P>>)
    requires h.public()==old(state)@.public,(host.strategy().choose)(h.public())==Some(d::Action::Start(g.owner())),
        d::chosen(old(state)@,g.owner(),d::Role::Corrupt),!old(state)@.locals.contains_key(g.owner()),g.owner()<coins.len(),
        g.selected().coins@==coins[g.owner() as int],g.selected().address.socket==g.owner(),
    ensures final(state)@==d::accept(coins,host.strategy(),old(state)@,d::Action::Start(g.owner()),crate::machine::Event::Local),
        out matches Some(s) ==> s.addr()==g.selected().address && s.owner()==g.owner() &&
            s.noise().first()==final(first)@ && s.noise().session()==(confined_boundary::handshake::Session{key:*key,binding:*binding}) &&
            s.local()==final(state)@.locals[g.owner()],
{
    let own=host.initial(h,g.i,&g.seed.coins);
    proof{d::coins_used(coins,host.strategy(),state@,g.owner());*state=Ghost(d::accept(coins,host.strategy(),state@,d::Action::Start(g.owner()),crate::machine::Event::Local));}
    let handshake=nk::initiate(g.seed.initiator,key,binding,first)?;
    Some(Started{i:g.i,address:g.seed.address,handshake,own})
}
pub open spec fn recipient(addr:Address)->g::Address{(addr.attempt,addr.context)}
pub open spec fn available(c:a::Config,local:a::Local,addr:Address,i:nat)->bool{
    &&& !c.parties.initial.contains_key(i) && !c.parties.corrupt.contains_key(i) && !local.saved.contains_key(i)
    &&& !local.inbox.contains_key(i) && !c.recipients.contains_key(recipient(addr))
    &&& forall|x:g::Address|c.recipients.contains_key(x) ==> #[trigger] c.recipients[x]!=i
}
pub open spec fn designate_recipient<P:Primitives>(c:a::Config,addr:Address,i:nat,own:Bytes,id:Bytes,step:reg::Step)->a::Config{
    let ctx=c.parties;let who=reg::once::<P>(peer::Profile::Padded,i,id,61440,step);
    a::Config{recipients:c.recipients.insert(recipient(addr),i),parties:mix::Context{initial:ctx.initial.insert(i,own),corrupt:ctx.corrupt.insert(i,who),..ctx},..c}
}
pub struct Bound<P:Primitives>{member:reg::Enrollment<P>,addr:Address}
impl<P:Primitives> Bound<P>{
    pub closed spec fn registration(&self)->reg::Enrollment<P>{self.member}
    pub closed spec fn addr(&self)->Address{self.addr}
}
fn submit<P:Primitives>(s:Started<P>,second:&[u8],id:[u8;8],body:&[u8],scratch:&mut[u8],wire:&mut[u8],
    config:&mut Ghost<a::Config>,local:&mut Ghost<a::Local>,Ghost(step):Ghost<reg::Step>)->(out:Option<Bound<P>>)
    requires available(old(config)@,old(local)@,s.addr(),s.owner()),s.addr().socket==s.owner(),
    ensures out.is_none() ==> final(config)@==old(config)@ && final(local)@==old(local)@,
        out matches Some(b) ==> ({
            let r=b.registration();let c=final(config)@;let who=s.owner();let ch=r.seat().channel();
            let base=designate_recipient::<P>(old(config)@,s.addr(),who,s.local(),id@,step);
            &&& b.addr()==s.addr() && r.owner()==who && r.eligible() && r.origin()==base && r.algorithm()==step && r.request()==id@
            &&& ch.session()==s.noise().session() && ch.transcript()==seq![s.noise().first(),second@]
            &&& ch.sent().len()==1 && reg::requested(reg::Reservation{who:s.addr().socket,id,cap:61440,profile:peer::Profile::Padded,base:Ghost(base),step:Ghost(step)},ch)
            &&& final(wire)@==packet_game::packet_frame(P::seal_model(ch.send_key(),0,seq![],ch.sent()[0]))
            &&& ch.sent()[0].subrange(13,13+body.len() as int)==body@ && final(wire)@.len()==16425
            &&& c==r.config() && c.recipients==old(config)@.recipients.insert(recipient(s.addr()),who)
            &&& final(local)@==a::Local{saved:old(local)@.saved.insert(who,reg::armed(ch.receive_key(),s.local())),..old(local)@}
            &&& reg::waiting(r,final(local)@)
        }),
{
    let mut ch=nk::finish_initiator(s.handshake,second)?;
    let mut rec=vec![1u8];rec.extend_from_slice(&id);rec.extend_from_slice(body);
    if !op::send(&mut ch,&op::Kind::Request,16392,&rec,scratch,wire){return None;}
    let ghost base=designate_recipient::<P>(config@,s.address,s.i as nat,s.own@,id@,step);
    let reserve=reg::Reservation{who:s.i,id,cap:61440,profile:peer::Profile::Padded,base:Ghost(base),step:Ghost(step)};
    proof{
        assert(rec@.subrange(1,9) =~= id@);assert(rec@.subrange(9,rec.len() as int) =~= body@);
        let raw=ch.sent().last();assert(raw.subrange(4,4+rec.len() as int)==rec@);
        assert(raw.subrange(5,13) =~= id@);assert(raw.subrange(13,13+body.len() as int) =~= body@);
    }
    let r=reg::provision(reserve,ch);
    proof{
        *config=Ghost(r.config());
        *local=Ghost(a::Local{saved:local@.saved.insert(s.i as nat,reg::armed(ch.receive_key(),s.own@)),..local@});
    }
    proof{
        reg::seat_owner(r);assert(reg::waiting(r,local@));assert(wire@.len()==16425);
        assert(r.seat().channel()==ch);assert(config@.recipients==base.recipients);
        assert(r.seat().channel().sent()[0].subrange(13,13+body.len() as int)==body@);
        assert(reg::requested(reg::Reservation{who:s.address.socket,id,cap:61440,profile:peer::Profile::Padded,base:Ghost(base),step:Ghost(step)},ch));
    }
    Some(Bound{member:r,addr:s.address})
}
pub fn receive<P:Primitives>(b:Bound<P>,frame:&[u8],scratch:&mut[u8],dest:&mut[u8],Ghost(local):Ghost<a::Local>)->(out:Option<usize>)
    requires b.registration().eligible(),reg::waiting(b.registration(),local),
    ensures out matches Some(n) ==> ({
        let r=b.registration();let c=r.config();let cmd=a::Command{id:r.owner(),data:frame@.skip(4)};
        let rec=final(dest)@.take(n as int);let act=(r.algorithm())(r.origin().parties.initial[r.owner()],r.request(),Some(rec),(c.encode)(local.seen,cmd));
        let hit=a::invoke(c,local,cmd);
        &&& hit.1==a::Output::Ran(cmd,act.out) && hit.0.saved==local.saved.insert(r.owner(),reg::spent(act.next)) && hit.0.inbox==local.inbox
        &&& (c.parties.corrupt[r.owner()].authorize)(local.saved[r.owner()],r.request(),(c.encode)(local.seen,cmd)).0==Some(rec)
    }),
{reg::first(b.member,frame,scratch,dest,Ghost(local))}
pub proof fn route<P:Primitives>(b:Bound<P>,prior:a::Config,local:a::Local,rec:g::PrivateReply)
    requires rec.address==recipient(b.addr()),b.registration().config().recipients==prior.recipients.insert(recipient(b.addr()),b.registration().owner()),
    ensures ({let r=b.registration();let s=a::post(r.config(),local,seq![rec]);let i=r.owner();
        a::mail(s,i)==a::mail(local,i).push(rec) && forall|j:nat|j!=i ==> a::mail(s,j)==a::mail(local,j)}),
{
    let c=b.registration().config();let i=b.registration().owner();
    reveal_with_fuel(a::post,2);assert(seq![rec].drop_last() =~= seq![]);
    assert(a::mail(local,i)+seq![rec] =~= a::mail(local,i).push(rec));
}
pub open spec fn vacant<B,C>(z:i::Setup<B,C>,u:i::State<B,C>,addr:Address)->bool{
    let q=u.app.queue;
    &&& forall|j:int|0<=j<z.idx.len() && (j!=addr.socket || j<u.seats.len()) ==> recipient(#[trigger] z.idx[j])!=recipient(addr)
    &&& forall|k:crate::queue_game::Address|k.attempt==addr.attempt && k.context==addr.context ==>
        !q.0.0.used.contains(k) && !q.0.0.parked.contains_key(k) && !q.0.0.awaiting_receipt.contains_key(k)
        && !q.0.1.contains_key(k) && !q.1.contains_key(k) && !u.app.pending.contains_key(k)
}
pub fn install<P:Primitives,B,C>(s:Started<P>,second:&[u8],id:[u8;8],body:&[u8],scratch:&mut[u8],wire:&mut[u8],
    setup:&mut Ghost<i::Setup<B,C>>,state:&mut Ghost<i::State<B,C>>,Ghost(step):Ghost<reg::Step>)->(out:Option<Bound<P>>)
    requires vacant(old(setup)@,old(state)@,s.addr()),
        available(old(setup)@.config,old(state)@.actor.1,s.addr(),s.owner()),s.addr().socket==s.owner(),
    ensures out.is_none() ==> final(setup)@==old(setup)@ && final(state)@==old(state)@,
        out matches Some(b) ==> ({
            let r=b.registration();let ch=r.seat().channel();let oldstate=old(state)@;let local=oldstate.actor.1;
            &&& b.addr()==s.addr() && r.owner()==s.owner() && r.eligible() && r.request()==id@
            &&& r.origin()==designate_recipient::<P>(old(setup)@.config,s.addr(),s.owner(),s.local(),id@,step)
            &&& ch.session()==s.noise().session() && ch.transcript()==seq![s.noise().first(),second@]
            &&& final(wire)@==packet_game::packet_frame(P::seal_model(ch.send_key(),0,seq![],ch.sent()[0]))
            &&& ch.sent()[0].subrange(13,13+body.len() as int)==body@
            &&& final(setup)@==i::Setup{config:r.config(),..old(setup)@}
            &&& r.config().recipients==old(setup)@.config.recipients.insert(recipient(s.addr()),s.owner())
            &&& final(state)@==i::State{actor:(oldstate.actor.0,a::Local{saved:local.saved.insert(r.owner(),reg::armed(ch.receive_key(),s.local())),..local}),..oldstate}
            &&& reg::waiting(r,final(state)@.actor.1)
        }),
{
    let mut cfg=Ghost(setup@.config);let mut local=Ghost(state@.actor.1);
    let b=submit(s,second,id,body,scratch,wire,&mut cfg,&mut local,Ghost(step))?;
    proof{*setup=Ghost(i::Setup{config:cfg@,..setup@});*state=Ghost(i::State{actor:(state@.actor.0,local@),..state@});}
    Some(b)
}
pub enum Result {Refused,Stopped,Returned(usize)}
pub open spec fn matches<P:Primitives>(slot:Option<Bound<P>>,addr:Address)->bool{
    slot matches Some(b) && b.addr()==addr
}
pub fn dispatch<P:Primitives,D:confined_boundary::effects::Hash,B,C>(slot:&mut Option<Bound<P>>,addr:Address,frame:&[u8],scratch:&mut[u8],dest:&mut[u8],
    Ghost(z):Ghost<i::Setup<B,C>>,state:&mut Ghost<i::State<B,C>>,Ghost(input):Ghost<Bytes>,Ghost(signal):Ghost<Bytes>)->(out:Result)
    requires matches(*old(slot),addr) ==> ({
        let r=old(slot).unwrap().registration();let act=timed::Action::Extra(a::Command{id:r.owner(),data:frame@.skip(4)});
        &&& r.eligible() && r.config()==z.config && reg::waiting(r,old(state)@.actor.1)
        &&& i::turn(z,old(state)@)==Some((input,signal,act)) && i::plan(z,old(state)@,input,act) is Show
    }),
    ensures (out is Refused)==!matches(*old(slot),addr),out is Refused ==> *final(slot)==*old(slot),
        !(out is Refused) ==> final(slot).is_none(),!(out is Returned) ==> final(state)@==old(state)@,
        out matches Result::Returned(n) ==> ({
            let r=old(slot).unwrap().registration();let st=old(state)@;let v=final(state)@;
            let cmd=a::Command{id:r.owner(),data:frame@.skip(4)};let cfg=r.config();
            let next=(r.algorithm())(r.origin().parties.initial[r.owner()],r.request(),Some(final(dest)@.take(n as int)),(cfg.encode)(st.actor.1.seen,cmd));
            &&& v==i::take::<D,B,C>(z,st,crate::machine::Event::Local)
            &&& v.history==st.history.push(g::Round{signal,public:timed::Visible::Extra(a::Output::Ran(cmd,next.out)),private:seq![]})
            &&& v.actor.1.saved==st.actor.1.saved.insert(r.owner(),reg::spent(next.next)) && v.actor.1.inbox==st.actor.1.inbox
            &&& v.app==st.app && v.seats==st.seats
        }),
{
    let Some(member)=slot.as_ref() else{return Result::Refused;};
    if member.addr.socket!=addr.socket || member.addr.attempt!=addr.attempt || member.addr.context!=addr.context{return Result::Refused;}
    let b=slot.take().unwrap();let ghost r=b.registration();
    let Some(n)=receive(b,frame,scratch,dest,Ghost(state@.actor.1)) else{return Result::Stopped;};
    proof{let cmd=a::Command{id:r.owner(),data:frame@.skip(4)};let st=state@;
        reg::round(r,(z.ports)(i::views(st),i::phases(st)),crate::confirmation::source_world::<D>(),
            |x:crate::application::State|crate::ideal::project(x.2),true,i::core(z,st),st.actor.0,st.actor.1,input,cmd,((),st.tape[0]));
        *state=Ghost(i::visible::<D,B,C>(z,st,input,signal,timed::Action::Extra(cmd)));}
    Result::Returned(n)
}
// The nomination observes the rich host's projected prefix and current public signal.
pub trait Nominator<H:Cut>{
    spec fn ordinary(&self)->d::Policy<Bytes,Bytes>;
    spec fn view(&self,h:d::Trace<Bytes,Bytes>)->g::HostHistory<a::Event>;
    spec fn signal(&self,h:d::Trace<Bytes,Bytes>)->Bytes;
    spec fn nomination(&self,h:g::HostHistory<a::Event>,signal:Bytes)->Option<(usize,bool)>;
    fn decide(&self,h:&H)->(r:Option<(usize,bool)>)
        ensures self.nomination(self.view(h.public()),self.signal(h.public()))==r;
    fn setup(&self,h:&H,i:usize,seed:&[u8])->(s:Vec<u8>)
        ensures s@==(self.ordinary().start)(i as nat,seed@,h.public());
}
pub struct Public<T>{pub program:T}
impl<H:Cut,T:Nominator<H>> Host<H> for Public<T>{
    open spec fn strategy(&self)->d::Policy<Bytes,Bytes>{
        let p=self.program;let base=p.ordinary();
        d::Policy{choose:|h:d::Trace<Bytes,Bytes>|match p.nomination(p.view(h),p.signal(h)){
            Some((i,k))=>Some(d::Action::Designate(i as nat,if k{d::Role::Corrupt}else{d::Role::Honest})),
            None=>match (base.choose)(h){Some(d::Action::Designate(_,_))=>None,x=>x}},..base}
    }
    fn designate(&self,h:&H)->Option<(usize,bool)>{self.program.decide(h)}
    fn initial(&self,h:&H,i:usize,seed:&[u8])->Vec<u8>{self.program.setup(h,i,seed)}
}
pub fn choose_at<P:Primitives,H:Cut,T:Nominator<H>,B,C>(book:&mut Bank<P>,cut:&H,host:&Public<T>,
    roles:&mut Ghost<d::State<Bytes,Bytes>>,Ghost(coins):Ghost<Seq<Bytes>>,Ghost(z):Ghost<i::Setup<B,C>>,Ghost(st):Ghost<i::State<B,C>>,
    Ghost(input):Ghost<Bytes>,Ghost(signal):Ghost<Bytes>,Ghost(act):Ghost<timed::Action<a::Command>>)->(out:Option<Choice<P>>)
    requires i::turn(z,st)==Some((input,signal,act)),host.program.view(cut.public())==g::host_history(st.history),host.program.signal(cut.public())==signal,
        old(roles)@.public==cut.public(),old(book).seats().len()==coins.len(),
        forall|j:int|0<=j<coins.len() && (#[trigger] old(book).seats()[j]).is_some()==>
            !old(roles)@.role.contains_key(j as nat) && old(book).seats()[j].unwrap().address.socket==j &&
            old(book).seats()[j].unwrap().coins@==coins[j],
    ensures out.is_some()==(match host.program.nomination(g::host_history(st.history),signal){
            Some((i,_))=>i<old(book).seats().len() && old(book).seats()[i as int].is_some(),None=>false}),
        out.is_none() ==> final(book).seats()==old(book).seats() && final(roles)@==old(roles)@,
        out matches Some(c) ==> ({
            let i=match c{Choice::Honest(addr)=>addr.socket as nat,Choice::Corrupt(grant)=>grant.owner()};
            let r=if c is Honest{d::Role::Honest}else{d::Role::Corrupt};
            &&& host.program.nomination(g::host_history(st.history),signal)==Some((i as usize,c is Corrupt))
            &&& final(roles)@==d::accept(coins,host.strategy(),old(roles)@,d::Action::Designate(i,r),crate::machine::Event::Local)
            &&& final(book).seats()==old(book).seats().update(i as int,None) && old(book).seats()[i as int].is_some()
            &&& match c{Choice::Corrupt(g)=>g.selected()==old(book).seats()[i as int].unwrap() && g.selected().coins@==coins[i as int],
                Choice::Honest(addr)=>addr==old(book).seats()[i as int].unwrap().address}
        }),
{commit(book,cut,host,roles,Ghost(coins))}
}
