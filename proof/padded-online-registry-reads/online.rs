//! Finite read intervals over the current contents of the enrolled registry.
use vstd::prelude::*;
use confined_boundary::{effects::{Io,Hash},noise_nk::{Handshake,Primitives}};
use crate::{flights::session::split::{self,registry::{Registry,Seat}},wire_port as w,routing as r,server,
    forward::PublicPort,network_ideal as net,offer_buffer as o,ideal,eager,reader,application as a,schedule as s,joint as g,order};
verus! {
pub struct Cursor {pub owner:usize,pub phase:u8,pub offset:usize,pub ended:bool,pub frame:Seq<u8>}
pub struct Row {pub first:Option<Seq<u8>>,pub second:Option<Seq<u8>>,pub lane:Option<Cursor>}
pub type Image=Seq<Row>;
pub open spec fn view<P:Primitives>(seat:Seat<P>)->Row{
    let l=seat.live();
    Row{first:match seat.first(){Some(f)=>Some(f.flight().bytes()),None=>None},
        second:match seat.second(){Some(f)=>Some(f.flight().bytes()),None=>None},
        lane:match l.buffer(){Some(b)=>Some(Cursor{owner:b.owner(),phase:b.phase(),offset:b.offset(),ended:b.ended(),frame:l.sent()}),None=>None}}
}
pub open spec fn image<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>(book:&Registry<P,S,I,J>)->Image{
    Seq::new(book.seats().len(),|i:int|view(book.seats()[i]))
}
pub open spec fn hit(v:Cursor,k:w::Read)->bool{
    k.budget>0 && (k.phase==3 || k.phase==4) && v.owner==k.socket && v.phase==k.phase && v.offset==k.offset && !v.ended
}
pub open spec fn step(t:Image,k:w::Read)->(Image,Option<r::Answer>){
    if k.socket>=t.len() || k.budget==0 {(t,None)}else{
        let row=t[k.socket as int];
        if k.phase==1 || k.phase==2 {
            match (if k.phase==1{row.first}else{row.second}){Some(b) if k.offset<=b.len()=>(t,Some(w::slice(b,k))),_=>(t,None)}
        }else{match row.lane{
            Some(v) if hit(v,k)=>{
                let d=w::slice(v.frame,k);
                let next=Cursor{offset:(k.offset+d->Bytes_0.len()) as usize,ended:d->Bytes_1,..v};
                (t.update(k.socket as int,Row{lane:Some(next),..row}),Some(d))
            },
            _=>(t,None)
        }}
    }
}
pub fn direct<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io>(book:&mut Registry<P,S,I,J>,k:w::Read)
    ->(out:w::Reply)
    requires old(book).valid(),
    ensures final(book).valid(),final(book).resource()==old(book).resource(),final(book).sockets()==old(book).sockets(),
        final(book).local(old(book),k.socket),
        (image(final(book)),w::result(k,Some(out)))==step(image(old(book)),k),
{
    let ghost t=image(book);
    if k.phase==1 || k.phase==2 {return book.flight(k);}
    if k.phase!=3 && k.phase!=4{return w::Reply::Fragment(k,w::Part::Pending);}
    let ghost pre=book.seats();let out=book.fragment(k);let ghost next=image(book);
    proof{
        if k.socket<pre.len(){
            let i=k.socket as int;let lane=pre[i].live();
            if split::hit(lane,k){
                let b=lane.buffer().unwrap();let d=w::slice(lane.sent(),k);
                let expect=step(t,k).0;
                assert(next[i]==expect[i]);
                assert(next =~= expect) by {assert forall|j:int|0<=j<next.len() implies #[trigger] next[j]==expect[j] by {
                    if j!=i{assert(book.seats()[j]==pre[j]);}
                }}
            }else{assert(next[i]==t[i]);assert(next =~= t) by{
                assert forall|j:int|0<=j<t.len() implies #[trigger] next[j]==t[j] by {if j!=i{assert(book.seats()[j]==pre[j]);}}
            }}
        }
    }
    out
}

// A scheduler may choose its next read from the entire decoded history.
pub type Policy=spec_fn(Seq<Option<r::Answer>>)->Option<w::Read>;
pub open spec fn interval(t:Image,h:Seq<Option<r::Answer>>,policy:Policy,fuel:nat)->(Image,Seq<Option<r::Answer>>)
    decreases fuel,
{
    if fuel==0{(t,h)}else{match policy(h){None=>(t,h),Some(k)=>{let v=step(t,k);interval(v.0,h.push(v.1),policy,(fuel-1) as nat)}}}
}
pub trait Choose{
    spec fn policy(&self)->Policy;
    spec fn history(&self)->Seq<Option<r::Answer>>;
    fn next(&mut self)->(out:Option<w::Read>)
        ensures final(self).policy()==old(self).policy(),final(self).history()==old(self).history(),
            out==old(self).policy()(old(self).history());
    fn observe(&mut self,k:w::Read,out:&w::Reply) ensures final(self).policy()==old(self).policy(),
        final(self).history()==old(self).history().push(w::result(k,Some(*out)));
}
pub fn drive<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,H:Choose>(
    book:&mut Registry<P,S,I,J>,host:&mut H,Ghost(h):Ghost<Seq<Option<r::Answer>>>,fuel:usize)
    ->(history:Ghost<Seq<Option<r::Answer>>>)
    requires old(book).valid(),old(host).history()==h,
    ensures final(book).valid(),final(book).resource()==old(book).resource(),final(book).sockets()==old(book).sockets(),
        final(host).history()==history@,final(host).policy()==old(host).policy(),
        (image(final(book)),history@)==interval(image(old(book)),h,old(host).policy(),fuel as nat),
{
    let mut left=fuel;let mut hist=Ghost(h);
    while left>0
        invariant left<=fuel,book.valid(),book.resource()==old(book).resource(),book.sockets()==old(book).sockets(),
            host.policy()==old(host).policy(),host.history()==hist@,
            interval(image(book),hist@,host.policy(),left as nat)==interval(image(old(book)),h,old(host).policy(),fuel as nat),
        decreases left,
    {
        let Some(k)=host.next() else{return hist;};
        let out=direct(book,k);host.observe(k,&out);
        hist=Ghost(hist@.push(w::result(k,Some(out))));left-=1;
    }
    hist
}
// Ghost port for the decoded public boundary of the concrete direct reader.
pub struct Decoded {image:Ghost<Image>,calls:Ghost<nat>}
impl PublicPort for Decoded {
    type State=Image;type Command=w::Read;type Reply=Ghost<Option<r::Answer>>;
    closed spec fn state(&self)->Image{self.image@}
    closed spec fn calls(&self)->nat{self.calls@}
    open spec fn transition(t:Image,k:w::Read)->(Image,Self::Reply){let p=step(t,k);(p.0,Ghost(p.1))}
    fn dispatch(&mut self,k:w::Read)->(out:Self::Reply){
        let ghost p=step(self.image@,k);self.image=Ghost(p.0);self.calls=Ghost(self.calls@+1);Ghost(p.1)
    }
}
pub open spec fn gen()->net::Generator<Decoded>{
    net::Generator{
        ask:|m:net::Sim,n:net::Net,_|match n{net::Net::Read(q)=>w::query(m.0,q),net::Net::Launch=>None},
        finish:|m:net::Sim,n:net::Net,_,reply:Option<Ghost<Option<r::Answer>>>|(m.1,match n{
            net::Net::Read(q)=>if w::query(m.0,q).is_some(){
                match reply{Some(g)=>g@.unwrap_or(r::Answer::Absent),None=>r::Answer::Absent}
            }else{reader::known(m.0,q).unwrap_or(o::answer(m,q))},net::Net::Launch=>r::Answer::ZeroBudget}),
    }
}
pub proof fn generator_read<P:PublicPort<Command=w::Command,Reply=w::Reply>>(m:net::Sim,q:r::Read,c:Seq<u8>,
    out:Option<w::Reply>,rules:o::Rules)
    ensures ({
        let n=net::Net::Read(q);let k=w::query(m.0,q);
        &&& (w::generator::<P>(rules).ask)(m,n,c)==match k{Some(k)=>Some(w::Command::Fragment(k)),None=>None}
        &&& (gen().ask)(m,n,c)==k
        &&& (w::generator::<P>(rules).finish)(m,n,c,out)==(gen().finish)(m,n,c,
            match k{Some(k)=>Some(Ghost(w::result(k,out))),None=>None})
    }),
{}
pub open spec fn answer(x:net::State<Decoded>,q:r::Read)->r::Answer {
    match w::query(x.1.0,q){Some(k)=>step(x.0.1,k).1.unwrap_or(r::Answer::Absent),
        None=>reader::known(x.1.0,q).unwrap_or(o::answer(x.1,q))}
}
pub proof fn eager_read<D:Hash>(l:a::State,x:net::State<Decoded>,q:r::Read,b:g::Bytes,c:net::Coin)
    requires net::related::<Decoded>(l,x),
    ensures ({
        let act=s::Action::Read(q);let (m,event,private)=eager::world::<Decoded,D>(l.1,gen())(x,b,act,c);
        let (n,p,delivered)=order::world::<D>()(l,b,act,());
        &&& event==s::Public::Read(q,answer(x,q)) && private==seq![] && delivered==private
        &&& m.0.1==match w::query(x.1.0,q){Some(k)=>step(x.0.1,k).0,None=>x.0.1}
        &&& m.0.0==x.0.0 && m.1==(ideal::ingest(x.1.0,event),x.1.1)
        &&& p==event ==> net::related::<Decoded>(n,m)
    }),
{eager::transition::<Decoded,D>(l,x,gen(),s::Action::Read(q),b,c);}

pub fn serve_eager<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,I:Io,J:Io,D:Hash>(
    book:&mut Registry<P,S,I,J>,k:w::Read,Ghost(l):Ghost<a::State>,Ghost(x):Ghost<net::State<Decoded>>,
    Ghost(q):Ghost<r::Read>,Ghost(b):Ghost<g::Bytes>,Ghost(c):Ghost<net::Coin>)->(out:w::Reply)
    requires old(book).valid(),net::related::<Decoded>(l,x),x.0.1==image(old(book)),w::query(x.1.0,q)==Some(k),
    ensures final(book).valid(),final(book).resource()==old(book).resource(),final(book).sockets()==old(book).sockets(),
        ({
            let (m,event,private)=eager::world::<Decoded,D>(l.1,gen())(x,b,s::Action::Read(q),c);
            &&& m.0.1==image(final(book)) && private==seq![] && m.0.0==x.0.0
            &&& event==s::Public::Read(q,w::result(k,Some(out)).unwrap_or(r::Answer::Absent))
            &&& m.1==(ideal::ingest(x.1.0,event),x.1.1)
        }),
{
    let out=direct(book,k);proof{eager_read::<D>(l,x,q,b,c);}out
}

pub open spec fn available(t:Image,k:w::Read)->Option<Seq<u8>>{
    if k.socket>=t.len() || k.budget==0{None}else{
        let v=t[k.socket as int];
        if k.phase==1 || k.phase==2{
            match (if k.phase==1{v.first}else{v.second}){Some(b) if k.offset<=b.len()=>Some(b),_=>None}
        }else{match v.lane{Some(c) if hit(c,k)=>Some(c.frame),_=>None}}
    }
}
pub open spec fn ready(l:a::State,x:net::State<Decoded>,q:r::Read)->bool{
    match w::query(x.1.0,q){
        Some(k)=>available(x.0.1,k) matches Some(frame) &&
            r::slot(l.0[k.socket as int],k.phase as nat)==r::Slot::Present(frame),
        None=>q.budget==0 || q.address>=x.1.0.cursors.len() || x.1.0.cursors[q.address as int].phase>=5 ||
            (x.1.0.cursors[q.address as int].phase==0 && l.0[q.address as int].history.offer==o::slot(x.1.1,q.address)),
    }
}
pub proof fn matched<D:Hash>(l:a::State,x:net::State<Decoded>,q:r::Read,b:g::Bytes,c:net::Coin)
    requires net::related::<Decoded>(l,x),l.2.c.len()<=l.0.len(),ready(l,x,q),
    ensures ({
        let act=s::Action::Read(q);let (m,event,private)=eager::world::<Decoded,D>(l.1,gen())(x,b,act,c);
        let (n,p,delivered)=order::world::<D>()(l,b,act,());
        &&& event==p && private==delivered && net::related::<Decoded>(n,m)
    }),
{
    eager_read::<D>(l,x,q,b,c);w::representable(x.1.0,q);
    if let Some(k)=w::query(x.1.0,q){
        let f=available(x.0.1,k).unwrap();assert(step(x.0.1,k).1==Some(w::slice(f,k)));
        assert(l.0.take(l.2.c.len() as int)[k.socket as int]==l.0[k.socket as int]);
    }
}


pub type Schedule=spec_fn(Seq<s::Public>)->Option<(r::Read,g::Bytes,net::Coin)>;
pub open spec fn ready_interval<D:Hash>(l:a::State,x:net::State<Decoded>,next:Schedule,h:Seq<s::Public>,fuel:nat)->bool
    decreases fuel,
{
    if fuel==0{true}else{match next(h){None=>true,Some((q,b,c))=>{
        let (n,p,_)=order::world::<D>()(l,b,s::Action::Read(q),());
        let (m,_,_)=eager::world::<Decoded,D>(l.1,gen())(x,b,s::Action::Read(q),c);
        ready(l,x,q) && ready_interval::<D>(n,m,next,h.push(p),(fuel-1) as nat)
    }}}
}
pub open spec fn source_run<D:Hash>(l:a::State,next:Schedule,h:Seq<s::Public>,fuel:nat)->Seq<s::Public>
    decreases fuel,
{
    if fuel==0{h}else{match next(h){None=>h,Some((q,b,_))=>{
        let (n,p,_)=order::world::<D>()(l,b,s::Action::Read(q),());source_run::<D>(n,next,h.push(p),(fuel-1) as nat)
    }}}
}
pub open spec fn eager_run<D:Hash>(idx:Seq<crate::addressed::Address>,x:net::State<Decoded>,next:Schedule,h:Seq<s::Public>,fuel:nat)->Seq<s::Public>
    decreases fuel,
{
    if fuel==0{h}else{match next(h){None=>h,Some((q,b,c))=>{
        let (m,event,_)=eager::world::<Decoded,D>(idx,gen())(x,b,s::Action::Read(q),c);
        eager_run::<D>(idx,m,next,h.push(event),(fuel-1) as nat)
    }}}
}
pub proof fn ready_histories<D:Hash>(l:a::State,x:net::State<Decoded>,next:Schedule,h:Seq<s::Public>,fuel:nat)
    requires net::related::<Decoded>(l,x),l.2.c.len()<=l.0.len(),ready_interval::<D>(l,x,next,h,fuel),
    ensures source_run::<D>(l,next,h,fuel)==eager_run::<D>(l.1,x,next,h,fuel),decreases fuel,
{
    if fuel>0 {if let Some((q,b,c))=next(h){
        let act=s::Action::Read(q);let (n,p,_)=order::world::<D>()(l,b,act,());
        let (m,_,_)=eager::world::<Decoded,D>(l.1,gen())(x,b,act,c);
        matched::<D>(l,x,q,b,c);eager::transition::<Decoded,D>(l,x,gen(),act,b,c);
        ready_histories::<D>(n,m,next,h.push(p),(fuel-1) as nat);
    }}
}
pub proof fn terminal(t:Image,k:w::Read,c:Cursor)
    requires k.socket<t.len(),t[k.socket as int].lane==Some(c),hit(c,k),c.frame.len()==k.offset,
    ensures step(t,k).1==Some(r::Answer::Bytes(seq![],true)),step(step(t,k).0,k).1.is_none(),
{
    assert(c.frame.skip(k.offset as int) =~= Seq::empty());
}

}
