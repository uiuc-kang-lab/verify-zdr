// The native guard over an isolated sequence of returning generator calls.
use vstd::prelude::*;
verus! {
pub open spec fn modulus()->nat {0x100000000nat}
pub open spec fn signed64(x:int)->int {
    let unsigned=x%0x10000000000000000int;
    if unsigned<0x8000000000000000int {unsigned} else {unsigned-0x10000000000000000int}
}
pub struct Fields {pub fork_id:nat,pub request_limit:nat,pub time_limit:int,pub last:int,pub parent:Option<nat>}
pub struct Observation {pub fork_id:nat,pub now:int,pub parent:Option<nat>}
pub open spec fn due(s:Fields,count:nat,o:Observation)->bool {
    s.fork_id!=o.fork_id || (s.request_limit!=0 && count>=s.request_limit) ||
        (s.time_limit>0 && (o.now<s.last || signed64(o.now-s.last)>=s.time_limit)) ||
        (s.parent is Some && s.parent!=o.parent)
}
pub open spec fn stable(s:Fields,o:Observation)->bool {
    s.fork_id==o.fork_id && s.parent==o.parent &&
    (s.time_limit<=0 || (s.last<=o.now && 0<=o.now-s.last<0x8000000000000000int && o.now-s.last<s.time_limit))
}
pub open spec fn steps(s:Fields,c:nat,samples:Seq<Observation>)->Option<nat>
    decreases samples.len()
{
    if samples.len()==0 {Some(c)} else if due(s,c,samples[0]) {None}
    else {steps(s,(c+1)%modulus(),samples.drop_first())}
}
pub proof fn no_reseed(s:Fields,c:nat,samples:Seq<Observation>)
    requires c<modulus(),s.request_limit<modulus(),
        s.request_limit==0 || c+samples.len()<=s.request_limit,
        forall|i:int| 0<=i<samples.len() ==> stable(s,#[trigger] samples[i]),
    ensures steps(s,c,samples)==Some((c+samples.len())%modulus()),
    decreases samples.len()
{
    if samples.len()>0 {
        let rest=samples.drop_first();let next=(c+1)%modulus();
        assert forall|i:int| 0<=i<rest.len() implies stable(s,#[trigger] rest[i]) by {assert(rest[i]==samples[i+1]);}
        assert(stable(s,samples[0]));assert(!due(s,c,samples[0]));
        if s.request_limit>0 {assert(c+1<=s.request_limit<modulus());}
        no_reseed(s,next,rest);
    }
}
// The successful common reseed marks count=1; #477 counts the first actual
// child output, so this suffix of the at-most-100 draw sequence starts at 2.
pub proof fn after_first_reseed(s:Fields,samples:Seq<Observation>)
    requires samples.len()<=99,s.request_limit<modulus(),s.request_limit==0 || s.request_limit>=101,
        forall|i:int| 0<=i<samples.len() ==> stable(s,#[trigger] samples[i]),
    ensures steps(s,2,samples)==Some(2+samples.len())
{no_reseed(s,2,samples);}
pub proof fn threshold(s:Fields,c:nat,d:Observation)
    requires c==s.request_limit>0,stable(s,d),
    ensures due(s,c,d),!due(s,(c-1) as nat,d)
{}
pub proof fn rollback(s:Fields,d:Observation)
    requires s.time_limit>0,s.last>d.now,
    ensures due(s,0,d)
{}
} // verus!
