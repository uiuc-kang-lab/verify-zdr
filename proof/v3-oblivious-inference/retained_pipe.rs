//! Addressed handoff into a retained atomic pipe and its observable read results.
use crate::{addressed::{self,Address},experiment as e,joint as j};
use vstd::prelude::*;

verus! {

pub struct Pipe {
    pub held:Option<Seq<u8>>, pub buffered:Seq<u8>, pub closed:bool,
}
pub struct Tick {
    pub writer_done:bool, pub grant:bool, pub close_writer:bool,
}
pub type State=(e::State<()>,Pipe);
pub type Request=Option<(Address,nat)>;

// The protected client owns the private poll result. It can retain the
// record across backpressure. Only the selected recipient sees read returns.
pub open spec fn advance(owner:Address,s:State,c:Tick,cap:nat)->State {
    let (q,_,out)=addressed::poll(s.0,owner,c.writer_done);
    let held=if out.len()==1 {
        match out[0].reply {j::Reply::Record(bytes)=>Some(bytes), _=>s.1.held}
    } else {s.1.held};
    let fits=held.is_some() && s.1.buffered.len()+held.unwrap().len()<=cap;
    let write=c.grant && fits && !s.1.closed;
    (q, Pipe{
        held:if write {None} else {held},
        buffered:if write {s.1.buffered+held.unwrap()} else {s.1.buffered},
        closed:s.1.closed || c.close_writer,
    })
}

pub open spec fn amount(p:Pipe,n:nat)->nat {if n<p.buffered.len() {n} else {p.buffered.len()}}

pub open spec fn read(owner:Address,p:Pipe,req:Request)->(Pipe,Seq<j::PrivateReply>) {
    if req.is_none() || req.unwrap().0!=owner { (p,seq![]) } else {
        let n=req.unwrap().1; let k=amount(p,n);
        if k>0 || n==0 {
            (Pipe{buffered:p.buffered.skip(k as int),..p},seq![addressed::reply(owner,p.buffered.take(k as int))])
        } else if p.closed {
            (p,seq![j::PrivateReply{address:(owner.attempt,owner.context),reply:j::Reply::Closed}])
        } else { (p,seq![]) }
    }
}

pub proof fn custody(owner:Address,s:State,c:Tick,cap:nat)
    requires s.0.0.awaiting_receipt.contains_key(addressed::key(owner)),s.1.held.is_none(),!s.1.closed,
    ensures ({
        let m=s.0.0.awaiting_receipt[addressed::key(owner)].record;
        let next=advance(owner,s,c,cap);
        let accepted=c.writer_done && c.grant && s.1.buffered.len()+m.len()<=cap;
        &&& next.1.buffered==if accepted {s.1.buffered+m} else {s.1.buffered}
        &&& next.1.held==if c.writer_done && !accepted {Some(m)} else {None}
        &&& next.0.0.awaiting_receipt.contains_key(addressed::key(owner))==!c.writer_done
    }),
{}

// Compare only the bytes and closure status that the *current* read can
// reveal. A later close or a larger queued suffix can remain unobservable.
pub open spec fn equal_read(owner:Address,p:Pipe,q:Pipe,r:Request)->bool {
    if r.is_none() || r.unwrap().0!=owner {true} else {
        let n=r.unwrap().1;
        let a=amount(p,n);let b=amount(q,n);
        &&& a==b && p.buffered.take(a as int)==q.buffered.take(b as int)
        &&& n>0 && a==0 ==> p.closed==q.closed
    }
}
pub proof fn exact_read(owner:Address,p:Pipe,q:Pipe,r:Request)
    ensures equal_read(owner,p,q,r)==(read(owner,p,r).1==read(owner,q,r).1),
{
    if r.is_some() && r.unwrap().0==owner {
        let n=r.unwrap().1;let a=amount(p,n);let b=amount(q,n);
        assert(p.buffered.take(a as int).len()==a && q.buffered.take(b as int).len()==b);
        if a==0 {assert(p.buffered.take(a as int) =~= Seq::empty());}
        if b==0 {assert(q.buffered.take(b as int) =~= Seq::empty());}
        if n>0 && a==0 && p.closed {assert(read(owner,p,r).1[0].reply==j::Reply::Closed);}
        if n>0 && b==0 && q.closed {assert(read(owner,q,r).1[0].reply==j::Reply::Closed);}
        if a>0 {assert(read(owner,p,r).1[0].reply==j::Reply::Record(p.buffered.take(a as int)));}
        if b>0 {assert(read(owner,q,r).1[0].reply==j::Reply::Record(q.buffered.take(b as int)));}
        let x=read(owner,p,r).1;let y=read(owner,q,r).1;
        if a==0 && b==0 {
            if n==0 {assert(x =~= y);}
            else if p.closed==q.closed {assert(x =~= y);}
            else {assert(x.len()!=y.len());}
        } else if a==0 || b==0 {
            if x.len()==y.len() {assert(x[0].reply!=y[0].reply);}
        } else {
            if x==y {
                assert(x[0]==y[0]);
                assert(p.buffered.take(a as int)==q.buffered.take(b as int));
            } else if p.buffered.take(a as int)==q.buffered.take(b as int) {
                assert(x =~= y);
            }
        }
    }
}

pub type Backend<S,A,C,P> = spec_fn(S,A,C)->(S,P,Tick);
pub open spec fn world<S,A,C,P>(owner:Address,cap:nat,net:Backend<S,A,C,P>)
    ->j::World<(S,State),C,P,Request,A> {
    |st:(S,State),req:Request,act:A,coin:C| {
        let (next,public,tick)=net(st.0,act,coin);
        let (queue,p)=advance(owner,st.1,tick,cap);
        let (pipe,private)=read(owner,p,req);
        ((next,(queue,pipe)),public,private)
    }
}

pub open spec fn consistent<S,A,C,P>(owner:Address,cap:nat,ln:Backend<S,A,C,P>,rn:Backend<S,A,C,P>,
    env:j::Env<P,Request>,host:j::Host<P,A>,l:(S,State),r:(S,State),h:j::History<P>,lc:Seq<C>,rc:Seq<C>)->bool
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        let (ls,lp,lt)=ln(l.0,act,lc[0]);let (rs,rp,rt)=rn(r.0,act,rc[0]);
        let (lq,pl)=advance(owner,l.1,lt,cap);let (rq,pr)=advance(owner,r.1,rt,cap);
        let (ld,x)=read(owner,pl,cmd.0);let (rd,_)=read(owner,pr,cmd.0);
        &&& lp==rp && equal_read(owner,pl,pr,cmd.0)
        &&& consistent(owner,cap,ln,rn,env,host,(ls,(lq,ld)),(rs,(rq,rd)),
            h.push(j::Round{signal:cmd.1,public:lp,private:x}),lc.skip(1),rc.skip(1))
    }
}

pub proof fn exact_history<S,A,C,P>(owner:Address,cap:nat,ln:Backend<S,A,C,P>,rn:Backend<S,A,C,P>,
    env:j::Env<P,Request>,host:j::Host<P,A>,l:(S,State),r:(S,State),h:j::History<P>,lc:Seq<C>,rc:Seq<C>)
    requires lc.len()==rc.len(),
    ensures consistent(owner,cap,ln,rn,env,host,l,r,h,lc,rc)==
        (j::run(world(owner,cap,ln),env,host,l,h,lc)==j::run(world(owner,cap,rn),env,host,r,h,rc)),
    decreases lc.len(),
{
    let left=world(owner,cap,ln);let right=world(owner,cap,rn);
    j::exact_first(left,right,env,host,l,r,h,lc,rc);
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        exact_read(owner,advance(owner,l.1,ln(l.0,act,lc[0]).2,cap).1,
                         advance(owner,r.1,rn(r.0,act,rc[0]).2,cap).1,cmd.0);
        let (ls,x)=j::advance(left,host,l,h,cmd,lc[0]);let (rs,y)=j::advance(right,host,r,h,cmd,rc[0]);
        if x==y {
            let tail=h.push(x);let a=lc.skip(1);let b=rc.skip(1);
            exact_history(owner,cap,ln,rn,env,host,ls,rs,tail,a,b);
            j::exact_first(left,right,env,host,ls,rs,tail,a,b);
        }
    }
}
}

verus! {
// Two representations of the same record before the atomic write: still
// queued at the addressed functionality, or already held by its recipient.
pub open spec fn waiting(owner:Address,q:e::State<()>,buf:Seq<u8>,handed:bool)->State {
    let m=q.0.awaiting_receipt[addressed::key(owner)].record;
    (addressed::poll(q,owner,handed).0,
     Pipe{held:if handed {Some(m)} else {None},buffered:buf,closed:false})
}

pub proof fn backpressure(owner:Address,q:e::State<()>,buf:Seq<u8>,cap:nat,
    handed:bool,done:bool,grant:bool,req:Request)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),buf.len()<=cap,
    ensures ({
        let m=q.0.awaiting_receipt[addressed::key(owner)].record;
        let active=handed || done;
        let writes=active && grant && buf.len()+m.len()<=cap;
        let tick=Tick{writer_done:done,grant,close_writer:false};
        let (queue,p)=advance(owner,waiting(owner,q,buf,handed),tick,cap);
        let (next,reply)=read(owner,p,req);
        let visible=Pipe{held:None,buffered:if writes {buf+m} else {buf},closed:false};
        let (observed,rows)=read(owner,visible,req);
        &&& reply==rows
        &&& !writes ==> (queue,next)==waiting(owner,q,observed.buffered,active)
        &&& writes ==> (queue,next)==(addressed::poll(q,owner,true).0,observed)
    }),
{
    let current=waiting(owner,q,buf,handed);
    let tick=Tick{writer_done:done,grant,close_writer:false};
    if !handed {custody(owner,current,tick,cap);}
    else {assert(!current.0.0.awaiting_receipt.contains_key(addressed::key(owner)));}
}

// Arbitrarily different prior handoff times are erased at the first joint
// write. The equal next states support every subsequent shared continuation.
pub proof fn common_admission(owner:Address,q:e::State<()>,buf:Seq<u8>,cap:nat,
    hl:bool,hr:bool,dl:bool,dr:bool,req:Request)
    requires q.0.awaiting_receipt.contains_key(addressed::key(owner)),hl || dl, hr || dr,
        buf.len()+q.0.awaiting_receipt[addressed::key(owner)].record.len()<=cap,
    ensures ({
        let l=advance(owner,waiting(owner,q,buf,hl),Tick{writer_done:dl,grant:true,close_writer:false},cap);
        let r=advance(owner,waiting(owner,q,buf,hr),Tick{writer_done:dr,grant:true,close_writer:false},cap);
        &&& l==r && read(owner,l.1,req)==read(owner,r.1,req)
    }),
{
    backpressure(owner,q,buf,cap,hl,dl,true,None);
    backpressure(owner,q,buf,cap,hr,dr,true,None);
}
}
