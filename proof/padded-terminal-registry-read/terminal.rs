//! Relate one actual ticket completion to its enrolled reader and retained public bytes.
use vstd::prelude::*;
use confined_boundary::{effects::{Io,Hash},noise_nk::{Handshake,Primitives}};
use crate::{flights::session::split::registry::Registry,live_reads as live,pending::{self,Backend,Event,Returned,Table},
    eager,network_ideal as net,offer_buffer as o,wire_port as w,routing as r,server,schedule as s,joint as g};
verus! {

// The platform supplies the physical endpoint identifiers; none is inferred from payload equality.
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(J)]
pub struct Ids<B,I,J>{pub backend:spec_fn(B)->nat,pub client:spec_fn(I)->nat,pub service:spec_fn(J)->nat}
pub struct Ticket{pub key:w::Read,pub serial:nat,pub epoch:[u8;32],pub reader:nat,pub frame:Seq<u8>}
pub open spec fn pinned<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,B:Backend>(
    book:&Registry<P,S,I,J>,table:&Table<B>,ids:Ids<B,I,J>,t:Ticket)->bool{
    let k=t.key;let i=k.socket as int;
    &&& 1<=k.phase<=4 && k.budget>0 && k.offset<=t.frame.len()
    &&& i<book.seats().len() && i<book.sockets().len() && i<table.seats().len()
    &&& table.seats()[i].key()==Some(k) && table.seats()[i].ticket()==Some(t.serial)
    &&& (ids.backend)(table.seats()[i].device())==t.reader
    &&& t.reader==if k.phase==1 || k.phase==3 {(ids.service)(book.sockets()[i].1)}else{(ids.client)(book.sockets()[i].0)}
    &&& book.seats()[i].challenge()==t.epoch && live::available(live::image(book),k)==Some(t.frame)
}
// Snapshot an already submitted ticket without submitting or polling another call.
pub proof fn snapshot<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,B:Backend>(
    book:&Registry<P,S,I,J>,table:&Table<B>,ids:Ids<B,I,J>,k:w::Read)->(t:Ticket)
    requires book.valid(),table.valid(),1<=k.phase<=4,k.budget>0,
        k.socket<book.seats().len(),k.socket<table.seats().len(),
        table.seats()[k.socket as int].key()==Some(k) && table.seats()[k.socket as int].ticket().is_some(),
        live::available(live::image(book),k) matches Some(frame) && k.offset<=frame.len(),
        (ids.backend)(table.seats()[k.socket as int].device())==if k.phase==1 || k.phase==3{
            (ids.service)(book.sockets()[k.socket as int].1)
        }else{(ids.client)(book.sockets()[k.socket as int].0)},
    ensures pinned(book,table,ids,t),t.key==k,
        t.serial==table.seats()[k.socket as int].ticket().unwrap() && t.epoch==book.seats()[k.socket as int].challenge(),
{
    let i=k.socket as int;
    Ticket{key:k,serial:table.seats()[i].ticket().unwrap(),epoch:book.seats()[i].challenge(),
        reader:(ids.backend)(table.seats()[i].device()),frame:live::available(live::image(book),k).unwrap()}
}
pub open spec fn transfer(t:Ticket,v:Returned)->bool{
    match v{Returned::Data(b,_)=>{
        &&& t.key.offset+b.len()<=t.frame.len()
        &&& b@==t.frame.subrange(t.key.offset as int,t.key.offset+b.len())
        &&& b.len()==t.key.budget || t.key.offset+b.len()==t.frame.len()
    },_=>false}
}
pub proof fn agrees(t:Ticket,v:Returned)
    requires v.fits(t.key),transfer(t,v),t.key.budget>0,t.key.offset<=t.frame.len(),
    ensures w::slice(t.frame,t.key)==v.answer(),
{
    let k=t.key;let rest=t.frame.skip(k.offset as int);
    if let Returned::Data(b,end)=v {
        if b.len()==k.budget{assert(b@ =~= rest.take(k.budget as int));}
        else{assert(b@ =~= rest);}
    }
}

// A physical poll is performed once. A terminal outcome advances its logical registry
// observation once. The raw observer reply is local and never produces a second network read.
pub fn poll<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,B:Backend>(
    table:&mut Table<B>,book:&mut Registry<P,S,I,J>,k:w::Read,Ghost(t):Ghost<Ticket>,Ghost(ids):Ghost<Ids<B,I,J>>)
    ->(event:Event)
    requires old(table).valid(),old(book).valid(),pinned(old(book),old(table),ids,t),k==t.key,
    ensures final(table).valid(),final(book).valid(),final(table).local(old(table),k.socket),
        final(book).resource()==old(book).resource(),final(book).sockets()==old(book).sockets(),
        final(table).mem()==pending::memory(old(table).mem(),event),
        match event{
            Event::Complete(key,v)=>{
                let i=k.socket as int;let step=live::step(live::image(old(book)),k);
                &&& key==k && final(table).seats()[i].key().is_none()
                &&& final(table).seats()[i].device().submitted()==old(table).seats()[i].device().submitted()
                &&& final(table).seats()[i].device().finished()==old(table).seats()[i].device().finished()+1
                &&& live::image(final(book))==step.0 && final(book).local(old(book),k.socket)
                &&& transfer(t,v) ==> step.1==Some(v.answer())
            },
            Event::Wait(key)=>key==k && *final(book)==*old(book) && final(table).seats()[k.socket as int].ticket()==Some(t.serial),
            _=>*final(book)==*old(book),
        },
{
    let event=table.poll(k);
    if let Event::Complete(_,ref v)=event{
        let _reply=live::direct(book,k);
        proof{
            if transfer(t,*v){
                agrees(t,*v);
                assert(live::step(live::image(old(book)),k).1==Some(w::slice(t.frame,k)));
            }
        }
    }
    event
}
pub proof fn eager_terminal<D:Hash>(image:live::Image,t:Ticket,v:Returned,idx:Seq<crate::addressed::Address>,
    x:net::State<pending::CompletionPort>,rules:o::Rules,b:g::Bytes,c:net::Coin)
    requires w::query(x.1.0,pending::query(t.key))==Some(t.key),v.fits(t.key),transfer(t,v),
        t.key.budget>0,t.key.offset<=t.frame.len(),live::available(image,t.key)==Some(t.frame),
        x.0.1==Some(w::Reply::Fragment(t.key,v.part())),
    ensures ({
        let (m,event,privs)=eager::world::<pending::CompletionPort,D>(idx,w::generator::<pending::CompletionPort>(rules))(
            x,b,s::Action::Read(pending::query(t.key)),c);
        &&& live::step(image,t.key).1==Some(v.answer())
        &&& event==s::Public::Read(pending::query(t.key),live::step(image,t.key).1.unwrap())
        &&& privs==seq![] && m.0==(x.0.0,None) && m.1==(pending::memory(x.1.0,Event::Complete(t.key,v)),x.1.1)
        &&& ({
            let online=((x.0.0,image),x.1);
            let (n,returned,private)=eager::world::<live::Decoded,D>(idx,live::gen())(
                online,b,s::Action::Read(pending::query(t.key)),c);
            returned==event && private==privs && n.0==(x.0.0,live::step(image,t.key).0) && n.1==m.1
        })
    }),
{
    agrees(t,v);pending::eager_completion::<D>(t.key,v,idx,x,rules,b,c);
}
}
