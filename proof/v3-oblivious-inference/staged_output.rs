//! Public write and close opportunities for a privately staged addressed answer.
use crate::{addressed::{self,Address},experiment as e,joint as j,pipe_pages as pg,
    reader_tail as r,retained_pipe as p,write_skew as skew};
use vstd::prelude::*;

verus! {
pub struct Output {
    pub queue:e::State<()>, pub held:Option<Seq<u8>>, pub sent:bool, pub reader:r::Reader,
}

pub open spec fn custody(owner:Address,s:Output,m:Seq<u8>)->bool {
    let k=addressed::key(owner);
    let q=s.queue.0.awaiting_receipt;
    &&& s.reader.closed ==> s.sent
    &&& if s.sent {s.held.is_none() && !q.contains_key(k)}
        else if s.held.is_some() {s.held==Some(m) && !q.contains_key(k)}
        else {q.contains_key(k) && q[k].record==m}
}

pub open spec fn collect(owner:Address,s:Output,done:bool)->Output {
    let (q,buf)=p::advance(owner,(s.queue,p::Pipe{buffered:s.reader.data,held:s.held,closed:s.reader.closed}),
        p::Tick{writer_done:done,grant:false,close_writer:false},0);
    Output{queue:q,held:buf.held,..s}
}

pub open spec fn eligible(s:Output,page:nat,slots:nat,gate:bool)->bool {
    gate && !s.sent && !s.reader.closed && s.held.is_some() &&
        pg::admit(s.reader.layout,page,slots,s.held.unwrap().len())
}

pub open spec fn prepare(s:Output,page:nat,slots:nat,gate:bool)->(Output,Seq<u8>) {
    let write=eligible(s,page,slots,gate);
    let m=s.held.unwrap_or(Seq::empty());
    let queued=if write {r::Reader{data:s.reader.data+m,layout:pg::append(s.reader.layout,page,m.len()),
        ..s.reader}} else {s.reader};
    (Output{reader:queued,sent:s.sent || write,held:if write {None} else {s.held},..s},
        if write {m} else {Seq::empty()})
}

pub open spec fn deliver(owner:Address,s:Output,page:nat,slots:nat,gate:bool,close:bool,
    req:skew::Probe)->(Output,Seq<j::PrivateReply>) {
    let (queued,_)=prepare(s,page,slots,gate);
    let (reader,rows)=r::step(owner,queued.reader,queued.sent && close,req);
    (Output{reader,..queued},rows)
}

// The bounds leave sufficient range for signed FIONREAD after an append.
pub open spec fn valid(s:Output,page:nat,slots:nat,m:Seq<u8>)->bool {
    r::valid(s.reader,page,slots) && slots>0 && m.len()<page &&
        (s.sent || s.reader.data.len()+m.len()<=i32::MAX)
}

pub proof fn transition(owner:Address,s:Output,page:nat,slots:nat,m:Seq<u8>,
    done:bool,gate:bool,close:bool,req:skew::Probe)
    requires valid(s,page,slots,m),custody(owner,s,m),
    ensures ({
        let staged=collect(owner,s,done);
        let write=eligible(staged,page,slots,gate);
        let (next,_)=deliver(owner,staged,page,slots,gate,close,req);
        &&& custody(owner,staged,m) && custody(owner,next,m) && valid(next,page,slots,m)
        &&& write==(!s.sent && (s.held.is_some() || done) && gate &&
                pg::admit(s.reader.layout,page,slots,m.len()))
    }),
{
    let staged=collect(owner,s,done);
    let write=eligible(staged,page,slots,gate);
    let queued=if write {r::Reader{data:s.reader.data+m,layout:pg::append(s.reader.layout,page,m.len()),
        ..s.reader}} else {s.reader};
    if write {pg::append_shape(s.reader.layout,page,slots,m.len());}
    r::same_bytes(owner,queued,queued,page,slots,(s.sent || write) && close,(s.sent || write) && close,req);
}

pub type Backend<S,A,C,P>=spec_fn(S,A,C)->(S,P,bool,bool);
pub open spec fn world<S,A,C,P>(owner:Address,page:nat,slots:nat,net:Backend<S,A,C,P>)
    ->j::World<(S,Output),(C,bool),P,skew::Probe,A> {
    |s:(S,Output),req:skew::Probe,act:A,t:(C,bool)| {
        let (next,public,gate,close)=net(s.0,act,t.0);
        let (out,rows)=deliver(owner,collect(owner,s.1,t.1),page,slots,gate,close,req);
        ((next,out),public,rows)
    }
}

// Only the protected completion bits differ. At an admitted release
// opportunity, readiness in exactly one arm can split the endpoint states.
pub open spec fn tape<C>(t:Seq<(C,bool,bool)>,left:bool)->Seq<(C,bool)> {
    t.map_values(|v:(C,bool,bool)| (v.0,if left {v.1} else {v.2}))
}
pub open spec fn skewed<S,A,C,P>(owner:Address,page:nat,slots:nat,net:Backend<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Output),other_ready:bool,
    m:Seq<u8>,h:j::History<P>,t:Seq<(C,bool,bool)>)->bool decreases t.len(),
{
    if s.1.sent || t.len()==0 || env(h).is_none() {false} else {
        let cmd=env(h).unwrap();
        let gate=net(s.0,host(j::host_history(h),cmd.1),t[0].0).2;
        let other=other_ready || t[0].2;
        let (next,row)=j::advance(world(owner,page,slots,net),host,s,h,cmd,(t[0].0,t[0].1));
        (gate && pg::admit(s.1.reader.layout,page,slots,m.len())
            && (s.1.held.is_some() || t[0].1)!=other) ||
            skewed(owner,page,slots,net,env,host,next,other,m,h.push(row),t.skip(1))
    }
}

pub proof fn histories<S,A,C,P>(owner:Address,page:nat,slots:nat,net:Backend<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Output),other:Output,
    m:Seq<u8>,h:j::History<P>,t:Seq<(C,bool,bool)>)
    requires s.1.reader==other.reader,s.1.sent==other.sent,
        custody(owner,s.1,m),custody(owner,other,m),valid(s.1,page,slots,m),
    ensures ({
        let w=world(owner,page,slots,net);
        j::run(w,env,host,s,h,tape(t,true))!=j::run(w,env,host,(s.0,other),h,tape(t,false))
            ==> skewed(owner,page,slots,net,env,host,s,other.held.is_some(),m,h,t)
    }),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (_,_,gate,close)=net(s.0,host(j::host_history(h),cmd.1),t[0].0);
        transition(owner,s.1,page,slots,m,t[0].1,gate,close,cmd.0);
        transition(owner,other,page,slots,m,t[0].2,gate,close,cmd.0);
        let w=world(owner,page,slots,net);
        let l=tape(t,true); let r=tape(t,false);
        assert(l.skip(1) =~= tape(t.skip(1),true));
        assert(r.skip(1) =~= tape(t.skip(1),false));
        let (a,x)=j::advance(w,host,s,h,cmd,l[0]);
        let (b,y)=j::advance(w,host,(s.0,other),h,cmd,r[0]);
        if !skewed(owner,page,slots,net,env,host,s,other.held.is_some(),m,h,t) {
            assert(a.1.reader==b.1.reader && a.1.sent==b.1.sent && x==y);
            histories(owner,page,slots,net,env,host,a,b.1,m,h.push(x),t.skip(1));
        }
    }
}


}

verus! {
// Follow both public machines on the same reached history. Stop charging
// at the first public difference, asymmetric append, or visible close skew.
pub enum Cause { Public, Admission, Closure }
pub open spec fn first<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Backend<S,A,C,P>,right:Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    s:(S,Output),r:(R,Output),h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)->Option<Cause>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {None} else {
        let cmd=env(h).unwrap();
        let (a,x)=j::advance(world(owner,page,slots,left),host,s,h,cmd,lc[0]);
        let (b,y)=j::advance(world(owner,page,slots,right),host,r,h,cmd,rc[0]);
        let staged=collect(owner,s.1,lc[0].1);
        let size=s.1.reader.data.len() + if !s.1.sent && a.1.sent {staged.held.unwrap().len()} else {0nat};
        if x.public!=y.public {Some(Cause::Public)}
        else if a.1.sent!=b.1.sent {Some(Cause::Admission)}
        else if a.1.reader.closed!=b.1.reader.closed && r::samples_close(owner,size,cmd.0) {
            Some(Cause::Closure)
        } else {first(owner,page,slots,left,right,env,host,a,b,h.push(x),lc.skip(1),rc.skip(1))}
    }
}

pub proof fn joint<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Backend<S,A,C,P>,right:Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    s:(S,Output),other:(R,Output),m:Seq<u8>,h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)
    requires lc.len()==rc.len(),s.1.reader.data==other.1.reader.data,s.1.sent==other.1.sent,
        custody(owner,s.1,m),custody(owner,other.1,m),valid(s.1,page,slots,m),valid(other.1,page,slots,m),
    ensures ({
        let a=j::run(world(owner,page,slots,left),env,host,s,h,lc);
        let b=j::run(world(owner,page,slots,right),env,host,other,h,rc);
        let hit=first(owner,page,slots,left,right,env,host,s,other,h,lc,rc);
        &&& a!=b ==> hit.is_some()
        &&& hit==Some(Cause::Public) || hit==Some(Cause::Closure) ==> a!=b
    }),
    decreases lc.len(),
{
    let l=world(owner,page,slots,left);
    let rworld=world(owner,page,slots,right);
    j::exact_first(l,rworld,env,host,s,other,h,lc,rc);
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let act=host(j::host_history(h),cmd.1);
        let (_,_,lg,le)=left(s.0,act,lc[0].0);
        let (_,_,rg,re)=right(other.0,act,rc[0].0);
        transition(owner,s.1,page,slots,m,lc[0].1,lg,le,cmd.0);
        transition(owner,other.1,page,slots,m,rc[0].1,rg,re,cmd.0);
        let (a,x)=j::advance(l,host,s,h,cmd,lc[0]);
        let (b,y)=j::advance(rworld,host,other,h,cmd,rc[0]);
        if x.public==y.public && a.1.sent==b.1.sent {
            let write=a.1.sent && !s.1.sent;
            let la=if write {r::Reader{data:s.1.reader.data+m,
                layout:pg::append(s.1.reader.layout,page,m.len()),..s.1.reader}} else {s.1.reader};
            let rb=if write {r::Reader{data:other.1.reader.data+m,
                layout:pg::append(other.1.reader.layout,page,m.len()),..other.1.reader}} else {other.1.reader};
            if write {
                pg::append_shape(s.1.reader.layout,page,slots,m.len());
                pg::append_shape(other.1.reader.layout,page,slots,m.len());
            }
            r::same_bytes(owner,la,rb,page,slots,a.1.sent && le,b.1.sent && re,cmd.0);
            if x==y {
                joint(owner,page,slots,left,right,env,host,a,b,m,h.push(x),lc.skip(1),rc.skip(1));
                j::exact_first(l,rworld,env,host,a,b,h.push(x),lc.skip(1),rc.skip(1));
            }
        }
    }
}
}

verus! {
pub type Pair<S,R,C,T,P,A>=j::Pair<(S,Output),(R,Output),(C,bool),(T,bool),P,skew::Probe,A>;

// Each pair may have its own genuine private record and adaptive strategy.
// The acceptance gap is normalized by total weight for nonempty laws of
// positive weight. An unmatched append is charged even if no probe saw it.
pub proof fn acceptance<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:Backend<S,A,C,P>,right:Backend<R,A,T,P>,rows:Seq<((Pair<S,R,C,T,P,A>,Seq<u8>),nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> {
        let (p,m)=(#[trigger] rows[i]).0; let l=p.left.1; let r=p.right.1;
        l.reader.data==r.reader.data && l.sent==r.sent && custody(owner,l,m) &&
            custody(owner,r,m) && valid(l,page,slots,m) && valid(r,page,slots,m)
    },
    ensures ({
        let l=world(owner,page,slots,left); let r=world(owner,page,slots,right);
        let a=|z:(Pair<S,R,C,T,P,A>,Seq<u8>)| j::bit(l,j::ltrial(z.0));
        let b=|z:(Pair<S,R,C,T,P,A>,Seq<u8>)| j::bit(r,j::rtrial(z.0));
        let event=|z:(Pair<S,R,C,T,P,A>,Seq<u8>)| {
            let p=z.0;
            if first(owner,page,slots,left,right,p.env,p.host,p.left,p.right,Seq::empty(),
                j::ltrial(p).tape,j::rtrial(p).tape).is_some() {1nat} else {0}
        };
        let x=crate::write_continuation::weighted(rows,a);
        let y=crate::write_continuation::weighted(rows,b);
        let risk=crate::write_continuation::weighted(rows,event);
        &&& x<=y+risk && y<=x+risk
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let ((p,m),w)=rows[0];
        let l=j::ltrial(p); let r=j::rtrial(p);
        joint(owner,page,slots,left,right,p.env,p.host,p.left,p.right,m,Seq::empty(),l.tape,r.tape);
        let e=if first(owner,page,slots,left,right,p.env,p.host,p.left,p.right,Seq::empty(),
            l.tape,r.tape).is_some() {1nat} else {0};
        let a=j::bit(world(owner,page,slots,left),l); let b=j::bit(world(owner,page,slots,right),r);
        assert(w*a<=w*b+w*e && w*b<=w*a+w*e) by(nonlinear_arith)
            requires a<=b+e,b<=a+e,w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies {
            let (p,m)=(#[trigger] rest[i]).0; let l=p.left.1; let r=p.right.1;
            l.reader.data==r.reader.data && l.sent==r.sent && custody(owner,l,m) &&
                custody(owner,r,m) && valid(l,page,slots,m) && valid(r,page,slots,m)
        } by {assert(rest[i]==rows[i+1]);}
        acceptance(owner,page,slots,left,right,rest);
    }
}
}
