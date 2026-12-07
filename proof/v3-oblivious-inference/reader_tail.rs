//! Ordinary pipe reader after the last append, including last-writer closure.
use crate::{addressed::Address,joint as j,pipe_pages as pages,retained_pipe as p,
    write_continuation::report,write_skew as skew};
use vstd::prelude::*;

verus! {

pub struct Reader { pub layout:Seq<pages::Page>, pub data:Seq<u8>, pub closed:bool }

pub open spec fn valid(r:Reader,page:nat,slots:nat)->bool {
    pages::valid(r.layout,page,slots) && pages::bytes(r.layout)==r.data.len()
        && r.data.len()<=i32::MAX
}

pub open spec fn step(owner:Address,r:Reader,close:bool,query:skew::Probe)
    ->(Reader,Seq<j::PrivateReply>) {
    let closed=r.closed || close;
    let size=pages::bytes(r.layout);
    let (data,layout,obs)=match query {
        skew::Probe::Read(req)=>{
            let pipe=p::Pipe{buffered:r.data,held:None,closed};
            let (next,rows)=p::read(owner,pipe,req);
            (next.buffered,pages::drain(r.layout,skew::demand(owner,req)),skew::Observation::Read(rows))
        },
        skew::Probe::Count(a) if a==owner=>(r.data,r.layout,skew::Observation::Count(size)),
        skew::Probe::Ready(a) if a==owner=>(r.data,r.layout,skew::Observation::Ready(size>0,closed)),
        _=>(r.data,r.layout,skew::Observation::Idle),
    };
    (Reader{layout,data,closed},report(owner,obs))
}

pub open spec fn samples_close(owner:Address,size:nat,query:skew::Probe)->bool {
    match query {
        skew::Probe::Read(req)=>size==0 && skew::demand(owner,req)>0,
        skew::Probe::Ready(a)=>a==owner,
        _=>false,
    }
}

pub proof fn same_bytes(owner:Address,l:Reader,r:Reader,page:nat,slots:nat,
    lc:bool,rc:bool,query:skew::Probe)
    requires valid(l,page,slots),valid(r,page,slots),l.data==r.data,
    ensures ({
        let (a,x)=step(owner,l,lc,query);
        let (b,y)=step(owner,r,rc,query);
        &&& valid(a,page,slots) && valid(b,page,slots) && a.data==b.data
        &&& (x==y)==(a.closed==b.closed || !samples_close(owner,l.data.len(),query))
    }),
{
    match query {
        skew::Probe::Read(req)=>{
            let n=skew::demand(owner,req);
            pages::drain_shape(l.layout,page,slots,n);
            pages::drain_shape(r.layout,page,slots,n);
            p::exact_read(owner,p::Pipe{buffered:l.data,held:None,closed:l.closed || lc},
                p::Pipe{buffered:r.data,held:None,closed:r.closed || rc},req);
        },
        skew::Probe::Ready(a) if a==owner=>{
            let (_,x)=step(owner,l,lc,query);
            let (_,y)=step(owner,r,rc,query);
            if x==y {assert(x[0].reply==y[0].reply);
                assert(x[0].reply->Record_0[0]==y[0].reply->Record_0[0]);}
        },
        _=>{},
    }
}

pub open spec fn world<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>)
    ->j::World<(S,Reader),(C,bool),P,skew::Probe,A> {
    |state:(S,Reader),req:skew::Probe,action:A,coin:(C,bool)| {
        let (s,pubrow)=net(state.0,action,coin.0);
        let (reader,private)=step(owner,state.1,coin.1,req);
        ((s,reader),pubrow,private)
    }
}

pub proof fn reader_suffix<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:S,l:Reader,r:Reader,page:nat,slots:nat,
    h:j::History<P>,tape:Seq<(C,bool)>)
    requires valid(l,page,slots),valid(r,page,slots),l.data==r.data,l.closed==r.closed,
    ensures j::run(world(owner,net),env,host,(s,l),h,tape)==
        j::run(world(owner,net),env,host,(s,r),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        same_bytes(owner,l,r,page,slots,tape[0].1,tape[0].1,cmd.0);
        let w=world(owner,net);
        let (ls,x)=j::advance(w,host,(s,l),h,cmd,tape[0]);
        let (rs,y)=j::advance(w,host,(s,r),h,cmd,tape[0]);
        reader_suffix(owner,net,env,host,ls.0,ls.1,rs.1,page,slots,h.push(x),tape.skip(1));
    }
}
}

verus! {

// Follow the left history until a reached observation separates the arms.
// The right side needs only its public state, close bit and coins; its
// byte stream follows from the common reads before the first difference.
pub open spec fn exposure<S,R,A,C,T,P>(owner:Address,
    left:skew::Public<S,A,C,P>,right:skew::Public<R,A,T,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Reader),rs:R,closed:bool,
    h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)->Option<(nat,j::Difference)>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {None} else {
        let cmd=env(h).unwrap();
        let action=host(j::host_history(h),cmd.1);
        let (next,x)=j::advance(world(owner,left),host,s,h,cmd,lc[0]);
        let (next_r,public)=right(rs,action,rc[0].0);
        let last=closed || rc[0].1;
        if x.public!=public {Some((h.len(),j::Difference::Public))}
        else if next.1.closed!=last && samples_close(owner,s.1.data.len(),cmd.0) {
            Some((h.len(),j::Difference::Private))
        } else {
            exposure(owner,left,right,env,host,next,next_r,last,h.push(x),lc.skip(1),rc.skip(1))
        }
    }
}

pub proof fn retains<S,A,C,P>(w:j::World<S,C,P,skew::Probe,A>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:S,h:j::History<P>,tape:Seq<C>)
    ensures h.is_prefix_of(j::run(w,env,host,s,h,tape)),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let (next,row)=j::advance(w,host,s,h,env(h).unwrap(),tape[0]);
        retains(w,env,host,next,h.push(row),tape.skip(1));
        assert forall|i:int| 0<=i<h.len() implies
            #[trigger] j::run(w,env,host,s,h,tape)[i]==h[i] by {assert(h.push(row)[i]==h[i]);}
    }
}

pub proof fn exact_exposure<S,R,A,C,T,P>(owner:Address,
    left:skew::Public<S,A,C,P>,right:skew::Public<R,A,T,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Reader),r:(R,Reader),
    page:nat,slots:nat,h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)
    requires valid(s.1,page,slots),valid(r.1,page,slots),s.1.data==r.1.data,lc.len()==rc.len(),
    ensures ({
        let l=world(owner,left); let w=world(owner,right);
        let hit=exposure(owner,left,right,env,host,s,r.0,r.1.closed,h,lc,rc);
        let x=j::run(l,env,host,s,h,lc); let y=j::run(w,env,host,r,h,rc);
        &&& hit.is_none()==(x==y)
        &&& (if hit.is_some() {Some(hit.unwrap().1)} else {None})==j::first(l,w,env,host,s,r,h,lc,rc)
        &&& hit.is_some() ==> ({
            let i=hit.unwrap().0 as int;
            &&& h.len()<=i<x.len() && i<y.len()
            &&& x.take(i)==y.take(i) && x[i]!=y[i]
        })
    }),
    decreases lc.len(),
{
    let l=world(owner,left); let w=world(owner,right);
    j::exact_first(l,w,env,host,s,r,h,lc,rc);
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (ls,x)=j::advance(l,host,s,h,cmd,lc[0]);
        let (rs,y)=j::advance(w,host,r,h,cmd,rc[0]);
        same_bytes(owner,s.1,r.1,page,slots,lc[0].1,rc[0].1,cmd.0);
        if x!=y {
            retains(l,env,host,ls,h.push(x),lc.skip(1));
            retains(w,env,host,rs,h.push(y),rc.skip(1));
            let lx=j::run(l,env,host,s,h,lc);
            let ry=j::run(w,env,host,r,h,rc);
            assert(h.push(x)[h.len() as int]==x && h.push(y)[h.len() as int]==y);
            assert(h.push(x).is_prefix_of(lx) && h.push(y).is_prefix_of(ry));
            assert(lx[h.len() as int]==x && ry[h.len() as int]==y);
            assert(lx.take(h.len() as int) =~= h);
            assert(ry.take(h.len() as int) =~= h);
        } else {
            exact_exposure(owner,left,right,env,host,ls,rs,page,slots,h.push(x),lc.skip(1),rc.skip(1));
        }
    }
}
}

verus! {
pub type Pair<S,R,C,T,P,A> = j::Pair<(S,Reader),(R,Reader),(C,bool),(T,bool),P,skew::Probe,A>;

pub open spec fn reached<S,R,A,C,T,P>(owner:Address,left:skew::Public<S,A,C,P>,
    right:skew::Public<R,A,T,P>,p:Pair<S,R,C,T,P,A>)->Option<(nat,j::Difference)> {
    exposure(owner,left,right,p.env,p.host,p.left,p.right.0,p.right.1.closed,
        Seq::empty(),j::ltrial(p).tape,j::rtrial(p).tape)
}

pub proof fn coupled_reader_bound<S,R,A,C,T,P>(owner:Address,
    left:skew::Public<S,A,C,P>,right:skew::Public<R,A,T,P>,
    rows:Seq<(Pair<S,R,C,T,P,A>,nat)>,page:nat,slots:nat)
    requires forall|i:int| 0<=i<rows.len() ==> {
        let p=(#[trigger] rows[i]).0;
        valid(p.left.1,page,slots) && valid(p.right.1,page,slots) && p.left.1.data==p.right.1.data
    },
    ensures ({
        let l=|p:Pair<S,R,C,T,P,A>| j::bit(world(owner,left),j::ltrial(p));
        let r=|p:Pair<S,R,C,T,P,A>| j::bit(world(owner,right),j::rtrial(p));
        let event=|p:Pair<S,R,C,T,P,A>| if reached(owner,left,right,p).is_some() {1nat} else {0};
        let cost=crate::write_continuation::weighted(rows,event);
        let x=crate::write_continuation::weighted(rows,l);
        let y=crate::write_continuation::weighted(rows,r);
        &&& x<=y+cost && y<=x+cost
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (p,w)=rows[0];
        exact_exposure(owner,left,right,p.env,p.host,p.left,p.right,page,slots,Seq::empty(),
            j::ltrial(p).tape,j::rtrial(p).tape);
        let a=j::bit(world(owner,left),j::ltrial(p));
        let b=j::bit(world(owner,right),j::rtrial(p));
        let c=if reached(owner,left,right,p).is_some() {1nat} else {0};
        assert(a<=b+c && b<=a+c);
        assert(w*a<=w*b+w*c && w*b<=w*a+w*c) by(nonlinear_arith)
            requires a<=b+c,b<=a+c,w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies {
            let q=(#[trigger] rest[i]).0;
            valid(q.left.1,page,slots) && valid(q.right.1,page,slots) && q.left.1.data==q.right.1.data
        } by {assert(rest[i]==rows[i+1]);}
        coupled_reader_bound(owner,left,right,rest,page,slots);
    }
}
}

verus! {
// After the backlog is drained, an ideal that appends its sole answer
// and closes the last writer in one transition has no open nonempty state.
// grant is the admission decision in each of two sequential probe rounds.
pub open spec fn atomic_reader(owner:Address,answer:Seq<u8>,sent:bool,query:skew::Probe)
    ->skew::Observation {
    let p=p::Pipe{buffered:if sent {answer} else {Seq::empty()},held:None,closed:sent};
    skew::probe(owner,p,query).1
}

pub proof fn count_then_open(owner:Address,answer:Seq<u8>,sent:bool,grant:bool)
    ensures !({
        let count=atomic_reader(owner,answer,sent,skew::Probe::Count(owner));
        let ready=atomic_reader(owner,answer,sent || grant,skew::Probe::Ready(owner));
        count is Count && count->Count_0>0 && ready is Ready && !ready->Ready_1
    }),
{}
}

verus! {
// Link observed read bytes, EAGAIN and EOF to the original addressed
// reply encoding. Only a positive-demand empty read on a closed pipe
// encodes Closed; a zero-demand read returns an empty Record.
pub proof fn consuming_read(owner:Address,data:Seq<u8>,used:nat,k:nat,n:nat)
    requires used<=data.len(),k<=2,
    ensures ({
        let bytes=if k==0 {Seq::empty()} else {data.skip(used as int)};
        let pipe=p::Pipe{held:None,buffered:bytes,closed:k==2};
        let (next,rows)=p::read(owner,pipe,Some((owner,n)));
        let got=crate::recipient_probes::result(data,used,k,crate::recipient_probes::Cmd::Read(n));
        match got {
            crate::recipient_probes::Reply::Again=>rows.len()==0 && next.buffered==bytes,
            crate::recipient_probes::Reply::Data(out)=>{
                let reply=if n>0 && out.len()==0 {
                    j::PrivateReply{address:(owner.attempt,owner.context),reply:j::Reply::Closed}
                } else {crate::addressed::reply(owner,out)};
                rows==seq![reply] && next.buffered==bytes.skip(out.len() as int)
            },
            _=>false,
        }
    }),
{
    let bytes=if k==0 {Seq::empty()} else {data.skip(used as int)};
    let size=if n<bytes.len() {n} else {bytes.len()};
    assert(bytes.take(size as int) =~= data.subrange(used as int,(used+size) as int));
    assert(bytes.skip(0) =~= bytes);
}
}

verus! {
// The other two atomic probes in the dispatch theorem preserve the
// buffer and produce the original application's addressed observations.
pub proof fn timed_metadata(owner:Address,r:Reader,data:Seq<u8>,used:nat,k:nat,page:nat,slots:nat)
    requires valid(r,page,slots),used<=data.len(),k<=2,r.closed==(k==2),
        r.data==(if k==0 {Seq::empty()} else {data.skip(used as int)}),
    ensures ({
        let (a,x)=step(owner,r,false,skew::Probe::Count(owner));
        let (b,y)=step(owner,r,false,skew::Probe::Ready(owner));
        let count=crate::recipient_probes::result(data,used,k,crate::recipient_probes::Cmd::Count);
        let ready=crate::recipient_probes::result(data,used,k,crate::recipient_probes::Cmd::Ready);
        &&& a==r && b==r
        &&& match count {crate::recipient_probes::Reply::Count(n)=>x==report(owner,skew::Observation::Count(n)),_=>false}
        &&& match ready {crate::recipient_probes::Reply::Ready(v,h)=>y==report(owner,skew::Observation::Ready(v,h)),_=>false}
    }),
{}
}
