use vstd::prelude::*;
use confined_boundary::{composition::Handler, header::Bytes, issued_experiment::Dated,
    issued_worlds::{self as single, Run}, noise_nk::Primitives, nitro_client::Initiator};
use crate::joint::{self as j, Address, PrivateReply, Reply};

verus! {

pub enum Phase { Checkpoint(usize), Finish(bool) } // true stops at the retained checkpoint
pub struct Action { pub address:Address, pub phase:Phase }
pub struct Public { pub address:Address, pub client:Bytes, pub server:Bytes } // increases since the preceding call
pub struct Raw { pub public:Public, pub private:Seq<PrivateReply> }
pub enum Cell { Fresh(usize), Held(usize,Dated) }
pub type Board=Map<Address,Cell>;
pub type Routes=Map<Address,usize>;

pub open spec fn injective(routes:Routes)->bool {
    forall|a:Address,b:Address| routes.contains_key(a) && routes.contains_key(b)
        && #[trigger] routes[a]==#[trigger] routes[b] ==> a==b
}
pub open spec fn initial(routes:Routes)->Board {
    Map::new(routes.dom(),|a:Address| Cell::Fresh(routes[a]))
}
pub open spec fn quiet(address:Address)->Public { Public{address,client:Seq::empty(),server:Seq::empty()} }
pub enum Event<P:Primitives,N:Initiator,H:Handler> {
    Cut(Dated,Raw), Return(Run<P,N,H>,Raw), Other(Raw),
}
pub open spec fn raw<P:Primitives,N:Initiator,H:Handler>(ev:Event<P,N,H>)->Raw {
    match ev { Event::Other(v)=>v, Event::Cut(_,v)=>v, Event::Return(_,v)=>v }
}
pub open spec fn selected(s:Board,a:Action)->bool {
    s.contains_key(a.address) && match (s[a.address],a.phase) {
        (Cell::Fresh(_),Phase::Checkpoint(k))=>k<=4,
        (Cell::Held(_,_),Phase::Finish(_))=>true, _=>false,
    }
}
pub open spec fn cut_ok(c:Dated,id:usize,k:usize)->bool {
    c.valid() && c.header().owner()==id && c.k()==k
}
pub open spec fn correct_return<P:Primitives,N:Initiator,H:Handler>(
    r:Run<P,N,H>,cut:Dated,id:usize,stop:bool)->bool {
    r.cut==cut && cut.header().owner()==id && match r.path {
        single::Path::Stopped=>stop,
        single::Path::Complete(x)=>!stop && x.pair.owner()==id, _=>false,
    }
}
pub open spec fn payload<P:Primitives,N:Initiator,H:Handler>(a:Address,r:Run<P,N,H>)->Raw {
    let v=single::observation(r);
    Raw{public:Public{address:a,client:v.client.skip(r.cut.word().len() as int),server:v.server},
        private:match v.private {
            Some((_,record))=>seq![PrivateReply{address:a,reply:Reply::Record(record)}], None=>Seq::empty(),
        }}
}
// A selected activation consumes only its own cell. A partial or failed call's
// genuine arm-local public and private output is supplied via Other.
pub open spec fn step<P:Primitives,N:Initiator,H:Handler>(s:Board,a:Action,e:Event<P,N,H>)
    ->(Board,Public,Seq<PrivateReply>) {
    let key=a.address;
    if !selected(s,a) {(s,quiet(key),Seq::empty())}
    else {
        match (s[key],a.phase,e) {
            (Cell::Fresh(id),Phase::Checkpoint(k),Event::Cut(c,_)) if cut_ok(c,id,k)=>
                (s.insert(key,Cell::Held(id,c)),Public{address:key,client:c.word().skip(c.header().base().len() as int),
                    server:Seq::empty()},Seq::empty()),
            (Cell::Held(id,cut),Phase::Finish(stop),Event::Return(r,_)) if correct_return(r,cut,id,stop)=>{
                let v=payload(key,r); (s.remove(key),v.public,v.private)
            },
            _=>{let v=raw(e);(s.remove(key),v.public,v.private)},
        }
    }
}
pub open spec fn world<P:Primitives,N:Initiator,H:Handler>()
    ->j::World<Board,Event<P,N,H>,Public,(),Action> {
    |s:Board,_:(),a:Action,e:Event<P,N,H>| step(s,a,e)
}
pub open spec fn relation(l:Board,r:Board)->bool {
    &&& l.dom()==r.dom()
    &&& forall|a:Address| l.contains_key(a) ==> match (#[trigger] l[a],#[trigger] r[a]){
        (Cell::Fresh(i),Cell::Fresh(j))=>i==j,
        (Cell::Held(i,c),Cell::Held(j,d))=>i==j && c.word()==d.word(), _=>false,
    }
}
pub type Compare<P,N,H> = spec_fn(Run<P,N,H>,Run<P,N,H>)->bool;
pub open spec fn certified<P:Primitives,N:Initiator,H:Handler>(l:Board,r:Board,
    a:Action,x:Event<P,N,H>,y:Event<P,N,H>,compare:Compare<P,N,H>)->bool {
    let key=a.address;
    if !selected(l,a) {true} else {
        match (l[key],r[key],a.phase,x,y) {
            (Cell::Fresh(i),Cell::Fresh(j),Phase::Checkpoint(k),Event::Cut(c,_),Event::Cut(d,_))=>
                cut_ok(c,i,k) && cut_ok(d,j,k) && c.header().base()==d.header().base()
                    && c.header().size()==d.header().size(),
            (Cell::Held(i,c),Cell::Held(j,d),Phase::Finish(stop),Event::Return(u,_),Event::Return(v,_))=>
                correct_return(u,c,i,stop) && correct_return(v,d,j,stop) && compare(u,v),
            _=>false,
        }
    }
}
pub proof fn advance<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Board,a:Action,
    x:Event<P,N,H>,y:Event<P,N,H>,compare:Compare<P,N,H>)
    requires relation(s,t),certified(s,t,a,x,y,compare),
        forall|u:Run<P,N,H>,v:Run<P,N,H>| #[trigger] compare(u,v) ==> single::observation(u)==single::observation(v),
    ensures ({
        let left=step(s,a,x); let right=step(t,a,y);
        &&& left.1==right.1 && left.2==right.2 && relation(left.0,right.0)
        &&& forall|b:Address| b!=a.address ==> #[trigger] left.0.contains_key(b)==s.contains_key(b)
            && (s.contains_key(b) ==> left.0[b]==s[b])
    }),
{
    let k=a.address;
    if s.contains_key(k) {assert(t.contains_key(k));let _=s[k];let _=t[k];}
    assert(selected(s,a)==selected(t,a));
    if selected(s,a) {
        match a.phase {
            Phase::Checkpoint(_) => {
                let c=x->Cut_0; let d=y->Cut_0;
                assert(c.word()==d.word());
                assert(s.insert(k,Cell::Held(s[k]->Fresh_0,c)).dom() =~= t.insert(k,Cell::Held(t[k]->Fresh_0,d)).dom());
            },
            Phase::Finish(_)=>{
                let u=x->Return_0;let v=y->Return_0;
                assert(compare(u,v));
                assert(payload(k,u)==payload(k,v));
                assert(s.remove(k).dom() =~= t.remove(k).dom());
            },
        }
    }
}
}
