//! Registry observations consumed by the eager experiment's original generator.
use vstd::prelude::*;
use confined_boundary::{effects::{Io,Hash},noise_nk::{Handshake,Primitives}};
use crate::{advantage,application as a,eager,flights::session::split::{self,registry::Registry},
    forward::PublicPort,ideal,joint as g,network_ideal as net,noise,offer_buffer as o,order,
    population as pop,queue_game as e,routing as r,schedule as s,server,wire_port as w,workers};
use crate::addressed::Address;
verus! {

pub enum Origin {Issued,Frame(w::Read,Seq<u8>),Pending(w::Read)}
pub struct Observation {command:w::Command,reply:w::Reply,origin:Ghost<Origin>}
impl Observation {
    pub closed spec fn command(&self)->w::Command {self.command}
    pub closed spec fn output(&self)->w::Reply {self.reply}
    pub closed spec fn origin(&self)->Origin {self.origin@}
    pub open spec fn certified(&self)->bool {
        match self.origin() {
            Origin::Issued=>match (self.command(),self.output()) {(w::Command::Issue(s,k),w::Reply::Issued(t,_,j,_))=>s==t && k==j,_=>false},
            Origin::Frame(k,bytes)=>self.command()==w::Command::Fragment(k) && w::result(k,Some(self.output()))==Some(w::slice(bytes,k)),
            Origin::Pending(k)=>self.command()==w::Command::Fragment(k) && w::result(k,Some(self.output())).is_none(),
        }
    }
}
pub fn issue<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>(
    book:&mut Registry<P,S,I,J>,nonce:[u8;32],context:usize,client:I,service:J)->(rec:Option<Observation>)
    requires old(book).valid(),
    ensures final(book).valid(),rec.is_none()==(old(book).seats().len()==old(book).limit()),
        rec matches Some(obs) ==> obs.certified() && obs.origin()==Origin::Issued && match obs.output(){
            w::Reply::Issued(id,ctx,key,bytes)=>id==old(book).seats().len() && ctx==context && key==nonce &&
                final(book).seats()[id as int].root().is_some()==bytes.is_some() &&
                (bytes matches Some(b) ==> final(book).seats()[id as int].root().unwrap().body()==b@),_=>false},
{
    let (id,bytes)=book.issue(nonce,client,service)?;
    Some(Observation{command:w::Command::Issue(id,nonce),reply:w::Reply::Issued(id,context,nonce,bytes),origin:Ghost(Origin::Issued)})
}

pub open spec fn emitted<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>(
    book:&Registry<P,S,I,J>,k:w::Read)->Option<Seq<u8>> {
    if k.phase==1 || k.phase==2 {
        match book.saved_flight(k) {Some(f) if k.budget>0 && k.offset<=f.bytes().len()=>Some(f.bytes()),_=>None}
    } else if k.socket<book.seats().len() && split::hit(book.seats()[k.socket as int].live(),k) {
        Some(book.seats()[k.socket as int].live().sent())
    } else {None}
}

pub fn observe<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>(
    book:&mut Registry<P,S,I,J>,k:w::Read)->(rec:Observation)
    requires old(book).valid(),1<=k.phase<=4,
    ensures final(book).valid(),final(book).local(old(book),k.socket),final(book).sockets()==old(book).sockets(),
        rec.certified(),rec.origin()==match emitted(old(book),k) {Some(b)=>Origin::Frame(k,b),None=>Origin::Pending(k)},
        k.phase<=2 ==> *final(book)==*old(book),
        k.phase>=3 && k.socket<old(book).seats().len() ==> {
            let oldrow=old(book).seats()[k.socket as int];let row=final(book).seats()[k.socket as int];
            row.handed()==oldrow.handed() && split::after(oldrow.live(),row.live(),k,rec.output())
        },
{
    let ghost image=emitted(book,k);
    let reply=if k.phase<=2 {book.flight(k)} else {book.fragment(k)};
    Observation{command:w::Command::Fragment(k),reply,origin:Ghost(match image{Some(b)=>Origin::Frame(k,b),None=>Origin::Pending(k)})}
}

// The first recorded command is at the end of the vector. Only the addressed
// public reply crosses the generator interface. The origin is proof-only.
pub struct Replay {records:Vec<Observation>,calls:Ghost<nat>}
impl Replay {
    // Consume the chronological observations in reverse so pop() replays the oldest first.
    pub fn from_history(history:Vec<Observation>)->(port:Self)
        ensures port.state()==history@.reverse(),port.calls()==0,
    {
        let mut pending=history;let mut records=Vec::new();
        while pending.len()>0
            invariant records@+pending@.reverse()==history@.reverse(),
            decreases pending.len(),
        {
            let ghost before=pending@;let rec=pending.pop().unwrap();
            assert(before.reverse() =~= seq![rec]+pending@.reverse());
            records.push(rec);
        }
        Replay{records,calls:Ghost(0)}
    }
}
impl PublicPort for Replay {
    type State=Seq<Observation>;type Command=w::Command;type Reply=w::Reply;
    closed spec fn state(&self)->Self::State {self.records@}
    closed spec fn calls(&self)->nat {self.calls@}
    open spec fn transition(state:Self::State,cmd:w::Command)->(Self::State,w::Reply){
        if state.len()==0 || state.last().command()!=cmd {(state,w::Reply::Unavailable)}else{(state.drop_last(),state.last().output())}
    }
    fn dispatch(&mut self,cmd:w::Command)->(out:w::Reply) {
        self.calls=Ghost(self.calls@+1);
        let Some(last)=self.records.last() else{return w::Reply::Unavailable;};
        let matches=match (&last.command,&cmd) {
            (w::Command::Issue(s,k),w::Command::Issue(t,j))=>{
                let same=k.as_slice()==j.as_slice();proof{if same {assert(*k =~= *j);}} s==t && same
            },
            (w::Command::Fragment(k),w::Command::Fragment(j))=>k.socket==j.socket && k.phase==j.phase && k.offset==j.offset && k.budget==j.budget,
            _=>false,
        };
        proof{assert(matches==(last.command()==cmd));}
        if !matches{return w::Reply::Unavailable;}
        match self.records.pop(){Some(rec)=>rec.reply,None=>w::Reply::Unavailable}
    }
}

pub open spec fn visible(l:a::State)->workers::Views {l.0.take(l.2.c.len() as int)}
pub open spec fn covered(l:a::State,x:net::State<Replay>,q:r::Read)->bool {
    let m=x.1.0;
    match w::query(m,q) {
        Some(k)=>x.0.1.len()>0 && {
            let rec=x.0.1.last();
            rec.certified() && match rec.origin(){
                Origin::Frame(key,bytes)=>key==k && r::slot(l.0[k.socket as int],k.phase as nat)==r::Slot::Present(bytes),
                _=>false,
            }
        },
        None=>q.budget==0 || q.address>=m.cursors.len() || m.cursors[q.address as int].phase>=5 ||
            (m.cursors[q.address as int].phase==0 && l.0[q.address as int].history.offer==o::slot(x.1.1,q.address)),
    }
}

// The query is still sent for an empty end probe of a retained phase.
// In particular a pending read cannot acquire the empty-return certificate.
pub proof fn read<D:Hash>(l:a::State,x:net::State<Replay>,q:r::Read,rules:o::Rules,b:g::Bytes,c:net::Coin)
    requires net::related::<Replay>(l,x),l.2.c.len()<=l.0.len(),covered(l,x,q),
    ensures ({
        let act=s::Action::Read(q);let answer=r::answer(visible(l),l.2.c,q);
        let gen=w::generator::<Replay>(rules);let (n,p,private)=order::world::<D>()(l,b,act,());
        let (m,event,delivered)=eager::world::<Replay,D>(l.1,gen)(x,b,act,c);
        &&& event==s::Public::Read(q,answer) && p==event && private==seq![] && delivered==private
        &&& net::related::<Replay>(n,m) && m.0.0==x.0.0 && m.1.1==x.1.1
        &&& m.1.0==ideal::ingest(x.1.0,event)
        &&& m.0.1==if w::query(x.1.0,q).is_some(){x.0.1.drop_last()}else{x.0.1}
        &&& forall|i:int| 0<=i<x.1.0.cursors.len() && i!=q.address ==> #[trigger] m.1.0.cursors[i]==x.1.0.cursors[i]
        &&& forall|i:int| 0<=i<x.1.0.seen.len() && i!=q.address ==> #[trigger] m.1.0.seen[i]==x.1.0.seen[i]
    }),
{
    let act=s::Action::Read(q);let gen=w::generator::<Replay>(rules);
    eager::transition::<Replay,D>(l,x,gen,act,b,c);
    if let Some(k)=w::query(x.1.0,q) {
        w::representable(x.1.0,q);
        assert(visible(l)[k.socket as int]==l.0[k.socket as int]);
        let rec=x.0.1.last();assert(rec.command()==w::Command::Fragment(k));
    }
}

pub proof fn pending<D:Hash>(idx:Seq<Address>,x:net::State<Replay>,q:r::Read,k:w::Read,rules:o::Rules,b:g::Bytes,c:net::Coin)
    requires w::query(x.1.0,q)==Some(k),x.0.1.len()>0,x.0.1.last().certified(),x.0.1.last().origin()==Origin::Pending(k),
    ensures ({
        let gen=w::generator::<Replay>(rules);let (m,event,private)=eager::world::<Replay,D>(idx,gen)(x,b,s::Action::Read(q),c);
        &&& event==s::Public::Read(q,r::Answer::Absent) && m.0.0==x.0.0 && private==seq![]
        &&& m.1.0.cursors[k.socket as int]==r::Cursor{phase:k.phase as nat+1,offset:0}
    }),
{w::representable(x.1.0,q);}

// This function takes an actual registry read and immediately instantiates the
// full eager world with its returned observation at the next public command.
pub fn execute_read<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,D:Hash>(
    book:&mut Registry<P,S,I,J>,k:w::Read,Ghost(l):Ghost<a::State>,Ghost(x):Ghost<net::State<Replay>>,
    Ghost(q):Ghost<r::Read>,Ghost(rules):Ghost<o::Rules>,Ghost(b):Ghost<g::Bytes>,Ghost(c):Ghost<net::Coin>)
    ->(rec:Observation)
    requires old(book).valid(),net::related::<Replay>(l,x),l.2.c.len()<=l.0.len(),w::query(x.1.0,q)==Some(k),
        emitted(old(book),k) matches Some(bytes) && r::slot(l.0[k.socket as int],k.phase as nat)==r::Slot::Present(bytes),
    ensures final(book).valid(),final(book).local(old(book),k.socket),final(book).sockets()==old(book).sockets(),rec.certified(),
        k.phase<=2 ==> *final(book)==*old(book),
        k.phase>=3 ==> k.socket<old(book).seats().len() && split::after(old(book).seats()[k.socket as int].live(),
            final(book).seats()[k.socket as int].live(),k,rec.output()),
        ({
            let start=((x.0.0,x.0.1.push(rec)),x.1);let act=s::Action::Read(q);
            let (n,p,private)=order::world::<D>()(l,b,act,());
            let (m,event,delivered)=eager::world::<Replay,D>(l.1,w::generator::<Replay>(rules))(start,b,act,c);
            &&& event==s::Public::Read(q,w::slice(emitted(old(book),k).unwrap(),k)) && p==event && delivered==private
            &&& net::related::<Replay>(n,m) && m.0==x.0 && m.1==(ideal::ingest(x.1.0,event),x.1.1)
        }),
{
    proof {w::representable(x.1.0,q);}
    let rec=observe(book,k);
    proof {
        let start=((x.0.0,x.0.1.push(rec)),x.1);
        read::<D>(l,start,q,rules,b,c);
        assert(x.0.1.push(rec).drop_last() =~= x.0.1);
    }
    rec
}

pub proof fn exact_end<D:Hash>(l:a::State,x:net::State<Replay>,q:r::Read,k:w::Read,bytes:Seq<u8>,
    rules:o::Rules,b:g::Bytes,c:net::Coin)
    requires net::related::<Replay>(l,x),l.2.c.len()<=l.0.len(),covered(l,x,q),w::query(x.1.0,q)==Some(k),
        x.0.1.last().origin()==Origin::Frame(k,bytes),k.offset==bytes.len(),
    ensures ({
        let (m,event,private)=eager::world::<Replay,D>(l.1,w::generator::<Replay>(rules))(x,b,s::Action::Read(q),c);
        &&& event==s::Public::Read(q,r::Answer::Bytes(seq![],true)) && private==seq![]
        &&& m.0.1==x.0.1.drop_last() && m.1.0.cursors[k.socket as int]==r::Cursor{phase:k.phase as nat+1,offset:0}
    }),
{
    w::representable(x.1.0,q);assert(bytes.skip(k.offset as int) =~= Seq::<u8>::empty());
    read::<D>(l,x,q,rules,b,c);
}

pub proof fn install_refusal<D:Hash>(idx:Seq<Address>,x:net::State<Replay>,nonce:[u8;32],id:usize,
    rules:o::Rules,b:g::Bytes)
    requires x.0.1.len()>0,x.0.1.last().certified(),x.0.1.last().origin()==Origin::Issued,
        x.1.0.cursors.len()<usize::MAX,x.1.1.len()==x.1.0.cursors.len()*o::width(),
        x.0.1.last().output()==w::Reply::Issued(x.1.0.cursors.len() as usize,id,nonce,None),
    ensures ({
        let i=x.1.0.cursors.len();
        let (m,event,private)=eager::world::<Replay,D>(idx,w::generator::<Replay>(rules))(x,b,s::Action::NextLaunch,((),nonce@));
        &&& event==s::Public::Launched(i) && private==seq![] && m.0.0==x.0.0 && m.0.1==x.0.1.drop_last()
        &&& m.1.0.cursors[i as int]==r::origin() && o::slot(m.1.1,i).is_none()
        &&& forall|j:nat|j<i ==> #[trigger] o::slot(m.1.1,j)==o::slot(x.1.1,j)
    }),
{
    o::challenge(x.1,nonce);o::append(x.1.1,x.1.0.cursors.len(),None);
}

// A refused issued offer is encoded as an empty offer slot. Its addressed
// phase-zero read is local. This is distinct from a pending physical fragment.
pub proof fn refused_offer<D:Hash>(l:a::State,x:net::State<Replay>,q:r::Read,rules:o::Rules,b:g::Bytes,c:net::Coin)
    requires net::related::<Replay>(l,x),l.2.c.len()<=l.0.len(),q.budget>0,q.address<l.2.c.len(),
        l.2.c[q.address as int].phase==0,l.0[q.address as int].history.offer.is_none(),o::slot(x.1.1,q.address).is_none(),
    ensures ({
        let (m,event,privs)=eager::world::<Replay,D>(l.1,w::generator::<Replay>(rules))(x,b,s::Action::Read(q),c);
        &&& event==s::Public::Read(q,r::Answer::Absent) && m.0==x.0 && privs==seq![]
        &&& m.1.0.cursors[q.address as int]==r::Cursor{phase:1,offset:0}
    }),
{read::<D>(l,x,q,rules,b,c);}

// Only read steps need a certificate. The eager receipt and poll actions may
// interleave freely, and future addressed queries depend on the reached view.
pub open spec fn schedule<D:Hash>(l:a::State,x:net::State<Replay>,rules:o::Rules,z:s::Schedule,
    t:Seq<()>,u:Seq<net::Coin>)->bool decreases t.len() {
    if t.len()==0 || u.len()==0 {true} else {match a::env(z,l.0.len())(l.2.h) {
        None=>true,Some((b,signal))=>{
            let act=(z.host)(g::host_history(l.2.h),signal);
            let n=order::world::<D>()(l,b,act,()).0;
            let m=eager::world::<Replay,D>(l.1,w::generator::<Replay>(rules))(x,b,act,u[0]).0;
            (act matches s::Action::Read(q) ==> covered(l,x,q)) && schedule::<D>(n,m,rules,z,t.skip(1),u.skip(1))
        }
    }}
}
pub proof fn no_miss<D:Hash>(l:a::State,x:net::State<Replay>,rules:o::Rules,z:s::Schedule,t:Seq<()>,u:Seq<net::Coin>)
    requires net::related::<Replay>(l,x),a::launches(l.2.h)==l.2.c.len(),l.2.c.len()<=l.0.len(),schedule::<D>(l,x,rules,z,t,u),
    ensures !eager::missed::<Replay,D>(l,x,w::generator::<Replay>(rules),z,t,u),
    decreases t.len(),
{
    if t.len()>0 && u.len()>0 {if let Some((b,signal))=a::env(z,l.0.len())(l.2.h) {
        let act=(z.host)(g::host_history(l.2.h),signal);let gen=w::generator::<Replay>(rules);
        if let s::Action::Read(q)=act {read::<D>(l,x,q,rules,b,u[0]);}
        eager::transition::<Replay,D>(l,x,gen,act,b,u[0]);
        let n=order::world::<D>()(l,b,act,()).0;let m=eager::world::<Replay,D>(l.1,gen)(x,b,act,u[0]).0;
        assert(n.2.h.drop_last() =~= l.2.h);
        no_miss::<D>(n,m,rules,z,t.skip(1),u.skip(1));
    }}
}

pub open spec fn row<N:noise::Primitives,D:Hash>(ws:workers::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,
    y:advantage::Setup<Replay>,rules:o::Rules,u:workers::Rows)->bool {
    let t=a::trial(workers::views::<N>(ws,u,false),idx,q,z,n);
    schedule::<D>(t.state,net::initial::<Replay>(q,(y.port)(u)),rules,z,t.tape,Seq::new(n,|i:int|(y.coins)(u,i as nat)))
}
proof fn sum<N:noise::Primitives,D:Hash>(law:a::Law<workers::Rows>,ws:workers::Workers,idx:Seq<Address>,q:e::State<()>,
    z:s::Schedule,n:nat,y:advantage::Setup<Replay>,rules:o::Rules)
    requires forall|i:int|0<=i<law.len() ==> row::<N,D>(ws,idx,q,z,n,y,rules,#[trigger] law[i].0),
    ensures g::shared_bit::passes(law,advantage::missed::<N,Replay,D>(ws,idx,q,z,n,y,w::generator::<Replay>(rules)))==0,
    decreases law.len(),
{
    if law.len()>0 {
        let u=law.last().0;let v=workers::views::<N>(ws,u,false);let t=a::trial(v,idx,q,z,n);
        net::common_start::<Replay>(v,idx,q,(y.port)(u));
        assert(row::<N,D>(ws,idx,q,z,n,y,rules,law[law.len()-1].0));
        no_miss::<D>(t.state,net::initial::<Replay>(q,(y.port)(u)),rules,z,t.tape,Seq::new(n,|i:int|(y.coins)(u,i as nat)));
        sum::<N,D>(law.drop_last(),ws,idx,q,z,n,y,rules);
    }
}
pub proof fn zero<N:noise::Primitives,D:Hash>(ws:workers::Workers,idx:Seq<Address>,q:e::State<()>,z:s::Schedule,n:nat,
    y:advantage::Setup<Replay>,rules:o::Rules)
    requires forall|i:int|0<=i<pop::rows(ws).len() ==> row::<N,D>(ws,idx,q,z,n,y,rules,#[trigger] pop::rows(ws)[i].0),
    ensures g::shared_bit::passes(pop::rows(ws),advantage::missed::<N,Replay,D>(ws,idx,q,z,n,y,w::generator::<Replay>(rules)))==0,
{sum::<N,D>(pop::rows(ws),ws,idx,q,z,n,y,rules);}
}
