use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::Hash,issued_worlds as single,
    noise_nk::Primitives,nitro_client::Initiator};
use crate::{dispatch::*,joint::{Address,Reply},relay::{self,Byte,Relay}};

verus! {

pub open spec fn location(c:Cell)->usize {
    match c { Cell::Fresh(i)=>i, Cell::Held(i,_)=>i }
}
pub open spec fn registered(s:Board,dir:Routes)->bool {
    forall|key:Address| #[trigger] s.contains_key(key) ==> dir.contains_key(key)
        && dir[key]==location(s[key])
}
pub proof fn first_board(dir:Routes)
    ensures registered(initial(dir),dir),relation(initial(dir),initial(dir)),
{}
pub proof fn preserves_registration<P:Primitives,N:Initiator,H:Handler>(s:Board,dir:Routes,
    a:Action,e:Event<P,N,H>)
    requires registered(s,dir),
    ensures registered(step(s,a,e).0,dir),
{
    let out=step(s,a,e).0;
    assert forall|key:Address| #[trigger] out.contains_key(key) implies dir.contains_key(key)
        && dir[key]==location(out[key]) by {
        if s.contains_key(key) {let _=dir[key];let _=s[key];}
    }
}
pub proof fn addressed_delivery<P:Primitives,N:Initiator,H:Handler,D:Hash>(
    s:Board,dir:Routes,a:Action,r:single::Run<P,N,H>,raw:Raw)
    requires registered(s,dir),injective(dir),s.contains_key(a.address),
        s[a.address] is Held,a.phase==Phase::Finish(false),
        correct_return(r,s[a.address]->Held_1,s[a.address]->Held_0,false),
        single::reached::<P,N,H,D>(r),
    ensures ({
        let q=step(s,a,Event::Return(r,raw)).2;
        let original=single::observation(r).private.unwrap();
        &&& single::observation(r).private.is_some() && q.len()==1
        &&& q[0].address==a.address && q[0].reply==Reply::Record(original.1)
        &&& dir.contains_key(a.address) && dir[a.address]==original.0
        &&& forall|b:Address| dir.contains_key(b) && #[trigger] dir[b]==original.0 ==> b==a.address
    }),
{
    let _=s[a.address];let _=dir[a.address];
}

// Consecutive read/write batches from either direction, including batches for other
// connections. Each committed byte belongs to the pipe used for this call.
pub struct Transfer {pub pipe:usize,pub to_service:bool,pub write:bool,pub bytes:Seq<u8>,pub after:Seq<Byte>}
pub open spec fn chain(start:Seq<Byte>,rows:Seq<Transfer>)->bool decreases rows.len(){
    rows.len()==0 || (relay::batch(start,rows[0].after,rows[0].pipe,rows[0].to_service,rows[0].write,rows[0].bytes)
        && chain(rows[0].after,rows.skip(1)))
}
pub open spec fn concat(rows:Seq<Transfer>,id:usize,d:bool)->Seq<u8> decreases rows.len(){
    if rows.len()==0 {Seq::empty()} else {
        (if rows[0].write && rows[0].pipe==id && rows[0].to_service==d {rows[0].bytes}else{Seq::empty()})
            +concat(rows.skip(1),id,d)
    }
}
pub proof fn projected(start:Seq<Byte>,rows:Seq<Transfer>,id:usize,d:bool)
    requires chain(start,rows),
    ensures relay::writes(if rows.len()==0 {start}else{rows.last().after},id,d)
        ==relay::writes(start,id,d)+concat(rows,id,d),
    decreases rows.len(),
{
    if rows.len()>0 {
        let first=rows[0];let rest=rows.skip(1);
        relay::batch_projection(start,first.after,first.pipe,first.to_service,first.write,first.bytes,id,d,true);
        projected(first.after,rest,id,d);
        if rest.len()>0 {assert(rest.last()==rows.last());}
        else {assert(first==rows.last());}
        let a=relay::writes(start,id,d);
        let b=if first.write && first.pipe==id && first.to_service==d {first.bytes}else{Seq::empty()};
        let c=concat(rest,id,d);
        assert((a+b)+c =~= a+(b+c));
        assert(a+Seq::empty() =~= a);
    } else {assert(relay::writes(start,id,d)+Seq::empty() =~= relay::writes(start,id,d));}
}
pub fn commit(pipe:&mut Relay,id:usize,d:bool,bytes:&[u8],quota:usize)->(out:(usize,Ghost<Transfer>))
    requires relay::legal(old(pipe).history()),
    ensures out.0<=bytes.len(),out.0<=quota,relay::legal(final(pipe).history()),
        out.1@.bytes==bytes@.take(out.0 as int) && out.1@.pipe==id && out.1@.to_service==d && out.1@.write,
        out.1@.after==final(pipe).history(),chain(old(pipe).history(),seq![out.1@]),
{
    let n=pipe.send(id,d,bytes,quota);
    let ghost item=Transfer{pipe:id,to_service:d,write:true,bytes:bytes@.take(n as int),after:pipe.history()};
    proof {assert(seq![item][0]==item);assert(seq![item].skip(1).len()==0);reveal_with_fuel(chain,2);}
    (n,Ghost(item))
}
pub fn receive(pipe:&mut Relay,id:usize,d:bool,dst:&mut[u8],quota:usize)->(out:(usize,Ghost<Transfer>))
    requires relay::legal(old(pipe).history()),
    ensures out.0<=final(dst).len(),out.0<=quota,relay::legal(final(pipe).history()),
        out.1@.bytes==final(dst)@.take(out.0 as int) && out.1@.pipe==id && out.1@.to_service==d && !out.1@.write,
        out.1@.after==final(pipe).history(),chain(old(pipe).history(),seq![out.1@]),
{
    let n=pipe.receive(id,d,dst,quota);
    let ghost item=Transfer{pipe:id,to_service:d,write:false,bytes:dst@.take(n as int),after:pipe.history()};
    proof {assert(seq![item][0]==item);assert(seq![item].skip(1).len()==0);reveal_with_fuel(chain,2);}
    (n,Ghost(item))
}
// Raw write grouping can differ between worlds. To realize an application row,
// each arm must attribute the total returned bytes to that actual turn and pipe.
pub proof fn output_on_pipe<P:Primitives,N:Initiator,H:Handler>(
    s:Board,a:Action,e:Event<P,N,H>,dir:Routes,start:Seq<Byte>,rows:Seq<Transfer>)
    requires dir.contains_key(a.address),chain(start,rows),
        concat(rows,dir[a.address],true)==step(s,a,e).1.client,
        concat(rows,dir[a.address],false)==step(s,a,e).1.server,
    ensures ({
        let end=if rows.len()==0{start}else{rows.last().after};let id=dir[a.address];
        &&& relay::writes(end,id,true)==relay::writes(start,id,true)+step(s,a,e).1.client
        &&& relay::writes(end,id,false)==relay::writes(start,id,false)+step(s,a,e).1.server
    }),
{
    projected(start,rows,dir[a.address],true);
    projected(start,rows,dir[a.address],false);
}
pub open spec fn increment(start:Seq<Byte>,rows:Seq<Transfer>,id:usize,d:bool)->Seq<u8> {
    let end=if rows.len()==0 {start} else {rows.last().after};
    relay::writes(end,id,d).skip(relay::writes(start,id,d).len() as int)
}
// The endpoint-owned suffix projection is equal across two independently
// grouped, locally realized FIFO journals. Neither journal is given to the host.
pub proof fn matched_wire<P:Primitives,N:Initiator,H:Handler>(
    l:Board,r:Board,a:Action,x:Event<P,N,H>,y:Event<P,N,H>,compare:Compare<P,N,H>,
    left:Seq<Byte>,right:Seq<Byte>,lx:Seq<Transfer>,ry:Seq<Transfer>,dir:Routes)
    requires relation(l,r),certified(l,r,a,x,y,compare),dir.contains_key(a.address),
        forall|u:single::Run<P,N,H>,v:single::Run<P,N,H>| #[trigger] compare(u,v)
            ==> single::observation(u)==single::observation(v),
        chain(left,lx),chain(right,ry),
        concat(lx,dir[a.address],true)==step(l,a,x).1.client,
        concat(lx,dir[a.address],false)==step(l,a,x).1.server,
        concat(ry,dir[a.address],true)==step(r,a,y).1.client,
        concat(ry,dir[a.address],false)==step(r,a,y).1.server,
    ensures forall|d:bool| #[trigger] increment(left,lx,dir[a.address],d)==increment(right,ry,dir[a.address],d),
{
    advance(l,r,a,x,y,compare);
    output_on_pipe(l,a,x,dir,left,lx);output_on_pipe(r,a,y,dir,right,ry);
    assert forall|d:bool| #[trigger] increment(left,lx,dir[a.address],d)==increment(right,ry,dir[a.address],d) by {
        let b=if d {step(l,a,x).1.client}else{step(l,a,x).1.server};
        let p=relay::writes(left,dir[a.address],d);let q=relay::writes(right,dir[a.address],d);
        assert((p+b).skip(p.len() as int) =~= b);assert((q+b).skip(q.len() as int) =~= b);
    }
}

}
