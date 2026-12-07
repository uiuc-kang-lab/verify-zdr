use vstd::prelude::*;
use crate::{bridge::Published,composition::{self,Handler,Transport},effects::{self,Hash},header::Bytes,
    issued_experiment::{self as ex,Dated},issued_joint,noise_nk::Primitives,nitro_client::Initiator,
    private_peer::{Delivery,PrivateWait}};

verus! {
// Everything in a completed suffix observation. An early stop has no response
// frame and no private recipient event; it retains its actual directed word.
pub struct Visible {
    pub checkpoint:Bytes,pub client:Bytes,pub server:Bytes,pub private:Option<(usize,Bytes)>,
}
pub struct Completed<P:Primitives,N:Initiator,H:Handler>{
    pub pair:PrivateWait<P>,pub publication:Published<P,N,H>,pub delivered:Delivery,pub end:Bytes,
}
pub enum Path<P:Primitives,N:Initiator,H:Handler>{Stopped,Complete(Completed<P,N,H>),Other(Visible)}
pub struct Run<P:Primitives,N:Initiator,H:Handler>{pub cut:Dated,pub path:Path<P,N,H>}
pub open spec fn observation<P:Primitives,N:Initiator,H:Handler>(run:Run<P,N,H>)->Visible{
    match run.path{
        Path::Other(v)=>v,
        Path::Stopped=>Visible{checkpoint:run.cut.word(),client:run.cut.word(),server:Seq::empty(),private:None},
        Path::Complete(r)=>Visible{checkpoint:run.cut.word(),client:r.end,server:effects::frame(r.publication.bytes()),
            private:Some((r.pair.owner(),r.delivered.record()))},
    }
}
pub open spec fn reached<P:Primitives,N:Initiator,H:Handler,D:Hash>(run:Run<P,N,H>)->bool{
    run.cut.valid() && match run.path {Path::Other(_)=>false,Path::Stopped=>true,Path::Complete(r)=>
        r.pair.valid() && ex::public_done::<P,N,H,D>(run.cut,r.publication,r.end)
        && issued_joint::peers(r.pair,r.publication)
        && issued_joint::private_result(r.pair,r.publication,r.delivered)}
}

// Only the observable selected producer result must agree. In particular unused
// response capacity or scratch bytes can differ in the two protected handlers.
pub open spec fn deterministic<H:Handler>(a:H,b:H,request:Bytes)->bool{
    forall|out:Bytes,other:Bytes,k:crate::Completion,l:crate::Completion,code:u8,tag:u8,x:Bytes,y:Bytes|
        #[trigger] a.allowed(request,out,k) && #[trigger] b.allowed(request,other,l)
        && #[trigger] composition::selected(k,out,code,x) && #[trigger] composition::selected(l,other,tag,y)
        ==> code==tag && x==y
}
pub open spec fn aligned<P:Primitives,N:Initiator,H:Handler>(a:Run<P,N,H>,b:Run<P,N,H>)->bool{
    &&& a.cut.header().base()==b.cut.header().base() && a.cut.header().owner()==b.cut.header().owner()
    &&& a.cut.k()==b.cut.k() && a.cut.header().size()==b.cut.header().size()
    &&& match (a.path,b.path){
        (Path::Stopped,Path::Stopped)=>true,
        (Path::Complete(x),Path::Complete(y))=>{
            let l=x.publication.call();let r=y.publication.call();
            &&& x.pair.clear()==y.pair.clear()
            &&& x.pair.original().send_key()==y.pair.original().send_key()
            &&& l.live.channel().send_key()==r.live.channel().send_key()
            &&& deterministic(l.before,r.before,x.pair.clear().skip(9))
        },
        _=>false,
    }
}
proof fn same_id(a:Bytes,id:Bytes,limit:usize) requires crate::records::response_valid(a,id,limit),
    ensures a.subrange(1,9)==id,{
    assert forall|j:int|0<=j<8 implies #[trigger] id[j]==a.subrange(1,9)[j] by {
        assert(a[j+1]==id[j]);
    }
    assert(a.subrange(1,9) =~= id);
}
pub proof fn equal<P:Primitives,N:Initiator,H:Handler,D:Hash>(a:Run<P,N,H>,b:Run<P,N,H>)
    requires reached::<P,N,H,D>(a),reached::<P,N,H,D>(b),aligned(a,b),
    ensures observation(a)==observation(b),
{
    assert(a.cut.word()==b.cut.word());
    if let Path::Complete(x)=a.path {
        let y=b.path->Complete_0;
        let l=x.publication.call();let r=y.publication.call();
        let m=x.pair.clear();let q=m.skip(9);
        x.pair.original().packet_operations(l.request,m);y.pair.original().packet_operations(r.request,m);
        assert(l.request==r.request);
        assert(issued_joint::private_result(x.pair,x.publication,x.delivered));
        assert(issued_joint::private_result(y.pair,y.publication,y.delivered));
        assert(x.delivered.record()==l.record && y.delivered.record()==r.record);
        assert(x.pair.clear()==m && y.pair.clear()==m);
        let (u,k)=choose|u:Bytes,k:crate::Completion|l.after.calls()==l.before.calls().push((q,u,k))
            && #[trigger] l.before.allowed(q,u,k) && composition::response_for(m,u,k,l.record,l.live.limits().1 as usize);
        let (v,j)=choose|v:Bytes,j:crate::Completion|r.after.calls()==r.before.calls().push((q,v,j))
            && #[trigger] r.before.allowed(q,v,j) && composition::response_for(m,v,j,r.record,r.live.limits().1 as usize);
        let left=l.record;let right=r.record;
        let xbody=left.subrange(10,left.len() as int);let ybody=right.subrange(10,right.len() as int);
        assert(composition::selected(k,u,left[9],xbody) && composition::selected(j,v,right[9],ybody));
        assert(left[9]==right[9] && xbody==ybody);
        assert(composition::response_for(m,u,k,left,l.live.limits().1 as usize));
        assert(composition::response_for(m,v,j,right,r.live.limits().1 as usize));
        same_id(left,m.subrange(1,9),l.live.limits().1 as usize);
        same_id(right,m.subrange(1,9),r.live.limits().1 as usize);
        assert(left.len()>=10 && right.len()>=10);
        assert(xbody.len()==left.len()-10 && ybody.len()==right.len()-10);
        assert(xbody.len()==ybody.len());
        assert(left.len()==right.len());
        assert forall|i:int| 0<=i<left.len() implies #[trigger] left[i]==right[i] by {
            if 1<=i<=8 {assert(left[i]==left.subrange(1,9)[i-1] && right[i]==right.subrange(1,9)[i-1]);}
            if i>=10 {assert(xbody[i-10]==ybody[i-10]);}
        }
        assert(left =~= right);
        l.live.channel().packet_operations(l.response,l.record);r.live.channel().packet_operations(r.response,r.record);
        assert(l.response==r.response);
        assert(x.end==y.end);
    }
}

pub struct Pair<P:Primitives,N:Initiator,H:Handler>{pub weight:nat,pub left:Run<P,N,H>,pub right:Run<P,N,H>}
pub struct Counts{pub total:nat,pub left:nat,pub right:nat,pub residual:nat}
pub open spec fn tally<P:Primitives,N:Initiator,H:Handler,D:Hash>(rows:Seq<Pair<P,N,H>>,test:spec_fn(Visible)->bool)->Counts
    decreases rows.len(),
{
    if rows.len()==0 {Counts{total:0,left:0,right:0,residual:0}} else {
        let c=tally::<P,N,H,D>(rows.drop_last(),test);let r=rows.last();let w=r.weight;
        let good=reached::<P,N,H,D>(r.left) && reached::<P,N,H,D>(r.right) && aligned(r.left,r.right);
        Counts{total:c.total+w,left:c.left+if test(observation(r.left)){w}else{0nat},
              right:c.right+if test(observation(r.right)){w}else{0nat},
              residual:c.residual+if good{0nat}else{w}}
    }
}
pub proof fn coupled<P:Primitives,N:Initiator,H:Handler,D:Hash>(rows:Seq<Pair<P,N,H>>,test:spec_fn(Visible)->bool)
    ensures ({let c=tally::<P,N,H,D>(rows,test);c.left<=c.right+c.residual && c.right<=c.left+c.residual && c.residual<=c.total}),
    decreases rows.len(),
{
    if rows.len()>0{
        coupled::<P,N,H,D>(rows.drop_last(),test);let r=rows.last();
        if reached::<P,N,H,D>(r.left) && reached::<P,N,H,D>(r.right) && aligned(r.left,r.right){
            equal::<P,N,H,D>(r.left,r.right);
        }
    }
}

// Construct the positive path witnesses at the actual joint harness return.
// A failed/incomplete run supplies no certificates, so its genuine observation
// must enter the broader paired population via Other.
pub fn trial<P:Primitives,N:Initiator,H:Handler,D:Hash,I:effects::Io,O:effects::Io>(
    cut:Dated,stop:bool,live:crate::bridge::Local<crate::bridge::Live<P,N>,I,H>,w:PrivateWait<P>,
    packet:alloc::vec::Vec<u8>,out:&mut O)->(r:(ex::End<P,N,H>,Ghost<Option<Run<P,N,H>>>))
    requires cut.valid(),old(out).observed()==cut.word(),w.valid(),packet@==w.cipher(),cut.header().packet()==w.cipher(),
        live.state().tied(live.owner()),live.handler().ready(),
    ensures match r.0 {
        ex::End::Stopped=>stop && r.1@ is Some && reached::<P,N,H,D>(r.1@.unwrap())
            && observation(r.1@.unwrap()).client==final(out).observed() && observation(r.1@.unwrap()).private==None,
        ex::End::Incomplete=>r.1@ is None,
        ex::End::Complete(s)=>r.1@ is Some && r.1@.unwrap().cut==cut
            && observation(r.1@.unwrap()).client==final(out).observed()
            && observation(r.1@.unwrap()).private==Some((w.owner(),s.private.record()))
            && (issued_joint::peers(w,s.audit@) ==> reached::<P,N,H,D>(r.1@.unwrap()))
            && s.audit@.call().before==live.handler()
            && s.audit@.call().after.calls().len()==live.handler().calls().len()+1,
    },
{
    let value=ex::resume::<P,N,H,D,I,O>(cut,stop,live,w,packet,out);
    let ghost trace=if value is Complete {
        let s=value->Complete_0;
        Some(Run{cut,path:Path::Complete(Completed{
            pair:w,publication:s.audit@,delivered:s.private,end:out.observed()})})
    } else if value is Stopped {
        Some(Run{cut,path:Path::Stopped})
    } else {None};
    (value,Ghost(trace))
}
}
