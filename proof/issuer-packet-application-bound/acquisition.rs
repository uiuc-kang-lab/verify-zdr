/// Instantiate pre-tape labels and fresh suffix tickets on retained sequential acquisitions.
pub mod issuer_acquisition_labels {
use super::*;
use acquired_issuer_handoff::{self as reached,SetupItem};
use issuer_trial_lift::{Arm,Before,Row};
use issuer_handoff::{Ticket,Experiment};
use multi_context::{PublicAttempt,End};
verus! {
/// This decision reads the published end and immediately preceding public attempt only.
pub open spec fn ready(items:Seq<SetupItem>)->bool {
    items.len()>=2 && match (items[items.len()-2],items.last()) {
        (SetupItem::Attempt(a),SetupItem::End(e))=>a.result==multi_context::ResultCode::Ready && e!=End::Terminal,
        _=>false,
    }
}
pub proof fn reached_gate(xs:Seq<PublicAttempt>,end:End)
    ensures ready(reached::setup(xs,end))==reached::opens(xs,end),
{
    let items=reached::setup(xs,end);
    if xs.len()>0 {assert(items[items.len()-2]==SetupItem::Attempt(xs.last()));}
}
pub open spec fn before<H>(z:Row<SetupItem,H>)->Before<SetupItem>{
    Before{issuer:z.issuer,prelude:z.prelude}
}
// Early stops do not synthesize a trial handoff. An open row retains all of H as
// supplied by the actual acquisition, paired with precisely the newly sampled trial.
pub open spec fn arm<H,S,C,P,U,A,E>(active:Law<Row<SetupItem,(H,Trial<S,C,P,U,A>)>>,
    ex:Experiment<(),SetupItem,(H,Trial<S,C,P,U,A>),S,C,P,U,A,E>)->Arm<Row<SetupItem,H>,SetupItem,(H,Trial<S,C,P,U,A>),S,C,P,U,A,E>{
    Arm{source:active,ex,before:|z:Row<SetupItem,H>|before(z),open:|v:Seq<SetupItem>|ready(v),
        embed:|z:Row<SetupItem,H>,t:Trial<S,C,P,U,A>|(z.live.unwrap(),t)}
}
pub proof fn from_reached<H,S,C,P,U,A,E>(active:Law<Row<SetupItem,(H,Trial<S,C,P,U,A>)>>,
    ex:Experiment<(),SetupItem,(H,Trial<S,C,P,U,A>),S,C,P,U,A,E>,z:Row<SetupItem,H>,t:Trial<S,C,P,U,A>,
    xs:Seq<PublicAttempt>,end:End)
    requires z.prelude==reached::setup(xs,end),z.live.is_some()==reached::opens(xs,end),
    ensures ({
        let t1=arm(active,ex).tag(z,t);
        &&& t1.issuer==z.issuer && t1.prelude==z.prelude && t1.seed==z.seed
        &&& t1.live==match z.live {Some(old)=>Some((old,t)),None=>None}
    }),
{reached_gate(xs,end);}
}
}
