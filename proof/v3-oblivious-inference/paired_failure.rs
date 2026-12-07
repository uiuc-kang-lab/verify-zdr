//! Compare two pre-EOF paths directly, including unequal observation budgets.
use crate::{addressed::Address,jittered_recipient::Clock,joint as j,pre_eof_failure as f,
    reader_tail as r,write_continuation::weighted,write_skew::Probe};
use vstd::prelude::*;

verus! {
pub enum Cause { Public, Closure, Stop }
pub type State<S>=(S,r::Reader,bool);
pub type Tape<C>=Seq<(C,bool)>;
pub type Arm<S,C>=(State<S>,Tape<C>);
pub type Pair<S,R,C,T>=(Arm<S,C>,Arm<R,T>);

// A public difference takes precedence on a round exposing both interfaces.
// Only the left pipe's bytes are needed along a common prefix.
pub open spec fn first<S,R,C,T,A,P>(owner:Address,ld:nat,rd:nat,l:Clock<S,A,C,P>,rnet:Clock<R,A,T,P>,
    env:j::Env<P,Probe>,host:j::Host<P,A>,s:State<S>,other:R,failed:bool,closed:bool,
    h:j::History<P>,lt:Tape<C>,rt:Tape<T>)->Option<Cause>
    decreases lt.len(),
{
    if env(h).is_none() {None}
    else if lt.len()==0 || rt.len()==0 {if lt.len()==rt.len() {None} else {Some(Cause::Stop)}}
    else {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        let (next,row)=j::advance(f::world(owner,ld,l),host,s,h,cmd,lt[0]);
        let (v,p,now,_,dispatch)=rnet(other,act,rt[0].0);
        let notified=failed || rt[0].1;
        let last=closed || (notified && now>=rd && dispatch);
        if row.public!=p {Some(Cause::Public)}
        else if next.1.closed!=last && r::samples_close(owner,s.1.data.len(),cmd.0) {Some(Cause::Closure)}
        else {first(owner,ld,rd,l,rnet,env,host,next,v,notified,last,h.push(row),lt.skip(1),rt.skip(1))}
    }
}

pub proof fn exact<S,R,C,T,A,P>(owner:Address,page:nat,slots:nat,ld:nat,rd:nat,l:Clock<S,A,C,P>,rnet:Clock<R,A,T,P>,
    env:j::Env<P,Probe>,host:j::Host<P,A>,s:State<S>,v:State<R>,h:j::History<P>,lt:Tape<C>,rt:Tape<T>)
    requires r::valid(s.1,page,slots),r::valid(v.1,page,slots),s.1.data==v.1.data,
    ensures first(owner,ld,rd,l,rnet,env,host,s,v.0,v.2,v.1.closed,h,lt,rt).is_some()==
        (j::run(f::world(owner,ld,l),env,host,s,h,lt)!=j::run(f::world(owner,rd,rnet),env,host,v,h,rt)),
    decreases lt.len(),
{
    let left=f::world(owner,ld,l);let right=f::world(owner,rd,rnet);
    if env(h).is_some() {
        let cmd=env(h).unwrap();
        if lt.len()>0 {
            let (ns,x)=j::advance(left,host,s,h,cmd,lt[0]);
            r::retains(left,env,host,ns,h.push(x),lt.skip(1));
        }
        if rt.len()>0 {
            let (nv,y)=j::advance(right,host,v,h,cmd,rt[0]);
            r::retains(right,env,host,nv,h.push(y),rt.skip(1));
        }
        if lt.len()>0 && rt.len()>0 {
            let act=host(j::host_history(h),cmd.1);
            let (ns,x)=j::advance(left,host,s,h,cmd,lt[0]);
            let (nv,y)=j::advance(right,host,v,h,cmd,rt[0]);
            r::same_bytes(owner,s.1,v.1,page,slots,ns.2 && f::gate(ld,l)(s.0,act,lt[0].0).3,
                nv.2 && f::gate(rd,rnet)(v.0,act,rt[0].0).3,cmd.0);
            if x==y {exact(owner,page,slots,ld,rd,l,rnet,env,host,ns,nv,h.push(x),lt.skip(1),rt.skip(1));}
            else {
                let a=j::run(left,env,host,s,h,lt);let b=j::run(right,env,host,v,h,rt);
                assert(a[h.len() as int]==x && b[h.len() as int]==y) by {
                    assert(h.push(x)[h.len() as int]==x && h.push(y)[h.len() as int]==y);
                    assert(h.push(x).is_prefix_of(a) && h.push(y).is_prefix_of(b));
                }
            }
        }
    }
}

pub open spec fn vote<S,C,A,P>(owner:Address,d:nat,net:Clock<S,A,C,P>,env:j::Env<P,Probe>,
    host:j::Host<P,A>,test:j::Test<P>,a:Arm<S,C>)->nat {
    if test(j::run(f::world(owner,d,net),env,host,a.0,Seq::empty(),a.1)) {1nat} else {0}
}

pub proof fn bound<S,R,C,T,A,P>(owner:Address,page:nat,slots:nat,ld:nat,rd:nat,l:Clock<S,A,C,P>,rnet:Clock<R,A,T,P>,
    env:j::Env<P,Probe>,host:j::Host<P,A>,test:j::Test<P>,rows:Seq<(Pair<S,R,C,T>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> ({
        let (a,b)=(#[trigger] rows[i]).0;
        r::valid(a.0.1,page,slots) && r::valid(b.0.1,page,slots) && a.0.1.data==b.0.1.data
    }),
    ensures ({
        let x=weighted(rows,|p:Pair<S,R,C,T>| vote(owner,ld,l,env,host,test,p.0));
        let y=weighted(rows,|p:Pair<S,R,C,T>| vote(owner,rd,rnet,env,host,test,p.1));
        let e=weighted(rows,|p:Pair<S,R,C,T>| if first(owner,ld,rd,l,rnet,env,host,p.0.0,p.1.0.0,
            p.1.0.2,p.1.0.1.closed,Seq::empty(),p.0.1,p.1.1).is_some() {1nat} else {0});
        &&& x<=y+e && y<=x+e
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let ((a,b),w)=rows[0];
        exact(owner,page,slots,ld,rd,l,rnet,env,host,a.0,b.0,Seq::empty(),a.1,b.1);
        let x=vote(owner,ld,l,env,host,test,a);let y=vote(owner,rd,rnet,env,host,test,b);
        let e=if first(owner,ld,rd,l,rnet,env,host,a.0,b.0.0,b.0.2,b.0.1.closed,Seq::empty(),a.1,b.1).is_some() {1nat} else {0};
        assert(w*x<=w*y+w*e && w*y<=w*x+w*e) by(nonlinear_arith)
            requires x<=y+e,y<=x+e;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies ({
            let (a,b)=(#[trigger] rest[i]).0;
            r::valid(a.0.1,page,slots) && r::valid(b.0.1,page,slots) && a.0.1.data==b.0.1.data
        }) by {assert(rest[i]==rows[i+1]);}
        bound(owner,page,slots,ld,rd,l,rnet,env,host,test,rest);
    }
}
}
