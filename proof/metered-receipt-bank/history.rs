use alloc::vec::Vec;
use crate::effects::Hash;
use crate::metered_receipt_bank::*;
use vstd::prelude::*;

verus! {
#[derive(Copy,Clone)]
pub enum Request<'a> {Register(Address),Call(Address,Input<'a>)}
pub enum Outcome {Registration(bool),Call(Reply)}
#[derive(Copy,Clone)]
pub enum Measure {Registrations,Work(Cost)}

pub open spec fn before(rows:Seq<Lane>,k:Address)->Option<State> {
    if exists|i:int|0<=i<rows.len() && (#[trigger] rows[i].state()).address==k {
        let i=choose|i:int|0<=i<rows.len() && (#[trigger] rows[i].state()).address==k;Some(rows[i].state())
    } else {None}
}
pub open spec fn total(rows:Seq<Lane>,m:Measure)->nat {
    match m {Measure::Registrations=>rows.len(),Measure::Work(metric)=>sum(rows,metric)}
}
pub open spec fn charged(rows:Seq<Lane>,request:Request,reply:Outcome,m:Measure)->nat {
    match (request,reply,m) {
        (Request::Register(_),Outcome::Registration(true),Measure::Registrations)=>1,
        (Request::Call(k,cmd),Outcome::Call(r),Measure::Work(metric))=>match before(rows,k) {
            Some(s)=>toll(s,cmd,r,metric),None=>0,
        },
        _=>0,
    }
}
pub open spec fn bound_step<D:Hash>(pre:Seq<Lane>,post:Seq<Lane>,request:Request,result:Outcome)->bool {
    match (request,result){
        (Request::Register(k),Outcome::Registration(added))=>added==before(pre,k).is_none() &&
            (if added{post.drop_last()==pre && post.len()==pre.len()+1 && post.last().state()==started(k)}
             else{post==pre}),
        (Request::Call(k,cmd),Outcome::Call(r))=>post.len()==pre.len() &&
            (before(pre,k).is_none() ==> r is Ignored && post==pre) &&
            forall|i:int| 0<=i<pre.len() ==> if (#[trigger] pre[i].state()).address==k {
                step::<D>(pre[i].state(),post[i].state(),cmd,r)
            } else {pre[i]==post[i]},
        _=>false,
    }
}
pub fn dispatch<D:Hash>(bank:&mut Bank<D>,request:Request)->(out:Outcome)
    requires old(bank).valid(),
    ensures final(bank).valid(),bound_step::<D>(old(bank).rows(),final(bank).rows(),request,out),
        forall|m:Measure| #[trigger] total(final(bank).rows(),m)==total(old(bank).rows(),m)+charged(old(bank).rows(),request,out,m) {
    let ghost s=bank.rows();
    match request {
        Request::Register(k)=>{
            let added=bank.register(k);let out=Outcome::Registration(added);
            assert forall|m:Measure| #[trigger] total(bank.rows(),m)==total(s,m)+charged(s,request,out,m) by {
                match m{Measure::Work(metric)=>{assert(bank.work(metric)==old(bank).work(metric));},_=>{}}
            };
            out
        },
        Request::Call(k,cmd)=>{
            let ghost at=before(s,k);
            let r=bank.act(k,cmd);
            proof {
                if at.is_some() {
                    let i=choose|i:int|0<=i<s.len() && (#[trigger] s[i].state()).address==k;
                    assert(at==Some(s[i].state()));
                    assert forall|m:Cost| #[trigger] bank.work(m)==sum(s,m)+toll(s[i].state(),cmd,r,m) by{
                        assert(old(bank).work(m)==sum(s,m));
                    };
                }
            }
            let out=Outcome::Call(r);
            assert forall|m:Measure| #[trigger] total(bank.rows(),m)==total(s,m)+charged(s,request,out,m) by {
                match m {
                    Measure::Work(metric)=>if let Some(x)=at {
                        assert(bank.work(metric)==sum(s,metric)+toll(x,cmd,r,metric));
                    },
                    _=>{},
                }
            };
            out
        },
    }
}
pub open spec fn spent(states:Seq<Seq<Lane>>,calls:Seq<Request>,results:Seq<Outcome>,m:Measure)->nat
    decreases calls.len() {
    if calls.len()==0 {0}
    else {spent(states.drop_last(),calls.drop_last(),results.drop_last(),m)+charged(states[calls.len()-1],calls.last(),results.last(),m)}
}
pub open spec fn aligned<D:Hash>(states:Seq<Seq<Lane>>,calls:Seq<Request>,results:Seq<Outcome>)->bool {
    states.len()==calls.len()+1 && results.len()==calls.len() &&
    forall|i:int|0<=i<calls.len() ==> #[trigger] bound_step::<D>(states[i],states[i+1],calls[i],results[i])
}
// Only the returned replies live at runtime. The sequence of actual before/after states is ghost.
#[verifier::loop_isolation(false)]
pub fn batch<D:Hash>(bank:&mut Bank<D>,calls:&[Request])->(out:(Vec<Outcome>,Ghost<Seq<Seq<Lane>>>))
    requires old(bank).valid(),
    ensures final(bank).valid(),aligned::<D>(out.1@,calls@,out.0@),
        out.1@[0]==old(bank).rows(),out.1@.last()==final(bank).rows(),
        forall|m:Measure| #[trigger] total(final(bank).rows(),m)==total(old(bank).rows(),m)+spent(out.1@,calls@,out.0@,m) {
    let mut out=Vec::<Outcome>::new();
    let ghost mut states=seq![bank.rows()];
    let mut i=0;
    while i<calls.len()
        invariant i<=calls.len(),out.len()==i,bank.valid(),states.len()==i+1,
            states[0]==old(bank).rows(),states.last()==bank.rows(),
            aligned::<D>(states,calls@.take(i as int),out@),
            forall|m:Measure| #[trigger] total(bank.rows(),m)==total(old(bank).rows(),m)+spent(states,calls@.take(i as int),out@,m),
        decreases calls.len()-i,
    {
        let ghost was=states;let ghost r0=out@;let ghost start=bank.rows();
        let call=calls[i];let result=dispatch(bank,call);out.push(result);
        proof{states=was.push(bank.rows());}
        let ghost oldcalls=calls@.take(i as int);let ghost newcalls=calls@.take(i as int+1);
        assert(newcalls=~=oldcalls.push(call));assert(newcalls.drop_last()=~=oldcalls);
        assert(states.drop_last()=~=was);assert(out@.drop_last()=~=r0);assert(states[i as int]==start);
        assert forall|j:int|0<=j<newcalls.len() implies #[trigger] bound_step::<D>(states[j],states[j+1],newcalls[j],out@[j]) by{
            if j<i{assert(states[j]==was[j] && states[j+1]==was[j+1] && newcalls[j]==oldcalls[j] && out@[j]==r0[j]);}
        };
        assert forall|m:Measure| #[trigger] total(bank.rows(),m)==total(old(bank).rows(),m)+spent(states,newcalls,out@,m) by{
            assert(total(bank.rows(),m)==total(start,m)+charged(start,call,result,m));
        };
        i+=1;
    }
    assert(calls@.take(i as int)=~=calls@);(out,Ghost(states))
}
}
