// Uses the original authentication ticket theorem on the maximum counters of a whole finite law.
verus! {
pub struct Config {
    pub epochs: nat,
    pub attempts: nat,
    pub quotas: [usize;7],
    pub commands: Option<usize>,
}

pub open spec fn channel(i:int) -> Input {
    if i==0 { Input::InitiatorReceive } else if i==1 { Input::InitiatorSend }
    else if i==2 { Input::ResponderReceive } else if i==3 { Input::ResponderSend }
    else if i==4 { Input::InitiatorFirst } else if i==5 { Input::ResponderFlight }
    else { Input::InitiatorFinish }
}

pub open spec fn replication(c:Config,i:int) -> nat {
    if i == 7 { first::flight_history::query_driver::positive(c.epochs) }
    else if i == 8 { 1 }
    else { first::flight_history::query_driver::positive(first::flight_history::query_driver::client_cap(c.epochs,c.attempts)) }
}

pub open spec fn capped(c:Config,i:int) -> nat {
    if 0 <= i < 7 {
        let slot = first::flight_history::query_driver::cap(channel(i),c.epochs,c.attempts);
        let port = if slot <= c.quotas@[i] { slot } else { c.quotas@[i] as nat };
        if c.commands.is_some() && c.commands.unwrap() < port { c.commands.unwrap() as nat } else { port }
    } else { replication(c,i) }
}

pub struct Observation {
    pub weight: nat,
    pub failed: bool,
    pub calls: Seq<Call>,
}

pub open spec fn weight(rows:Seq<Observation>,bad:bool) -> nat
    decreases rows.len(),
{
    if rows.len()==0 { 0 } else { weight(rows.drop_last(),bad)
        + if !bad || rows.last().failed { rows.last().weight } else { 0nat } }
}

pub open spec fn peak(rows:Seq<Observation>,ch:Input) -> nat
    decreases rows.len(),
{
    if rows.len()==0 { 0 } else {
        let before = peak(rows.drop_last(),ch);
        let now = first::flight_history::query_driver::calls(rows.last().calls,ch);
        if rows.last().weight>0 && before<now { now } else { before }
    }
}

pub open spec fn from_scheduler<G:TrafficOracle,P:PublicProjection,H:Digest>(c:Config,row:Observation) -> bool
    where G::Reply:SecondReply
{
    exists|q:Quota<G,P,H>| q.valid() && #[trigger] q.log()==row.calls && q.quotas()==c.quotas
        && q.horizon()==c.commands && q.machine().capacity(Side::Client)==c.attempts
        && q.machine().capacity(Side::Server)==c.epochs
}

pub proof fn population<G:TrafficOracle,P:PublicProjection,H:Digest>(c:Config,rows:Seq<Observation>,i:int)
    where G::Reply:SecondReply
    requires 0<=i<7,
        forall|j:int| 0<=j<rows.len() && (#[trigger] rows[j]).weight>0 ==> from_scheduler::<G,P,H>(c,rows[j]),
    ensures peak(rows,channel(i))<=capped(c,i), weight(rows,true)<=weight(rows,false),
    decreases rows.len(),
{
    if rows.len()>0 {
        assert forall|j:int| 0<=j<rows.drop_last().len() && (#[trigger] rows.drop_last()[j]).weight>0
            implies from_scheduler::<G,P,H>(c,rows.drop_last()[j]) by { assert(rows.drop_last()[j]==rows[j]); }
        population::<G,P,H>(c,rows.drop_last(),i);
        let r=rows.last();
        if r.weight>0 {
            assert(r == rows[rows.len()-1]);
            assert(from_scheduler::<G,P,H>(c,r));
            let q=choose|q:Quota<G,P,H>| q.valid() && #[trigger] q.log()==r.calls && q.quotas()==c.quotas
                && q.horizon()==c.commands && q.machine().capacity(Side::Client)==c.attempts
                && q.machine().capacity(Side::Server)==c.epochs;
            let ch=channel(i);
            assert(first::flight_history::ordinal(ch)==i);
            q.machine().check_meter(ch);
            count_length(r.calls,ch);
            assert(first::flight_history::query_driver::calls(r.calls,ch)<=c.quotas@[i]);
        }
    }
}

pub proof fn authentication_mass<G:TrafficOracle,P:PublicProjection,H:Digest>(
    c:Config, rows:Seq<Observation>, terms:Seq<packet_math::Term>,
    actual:packet_math::Assignment, cap:packet_math::Assignment,
) where G::Reply:SecondReply
    requires weight(rows,false)>0,
        forall|j:int| 0<=j<rows.len() && (#[trigger] rows[j]).weight>0 ==> from_scheduler::<G,P,H>(c,rows[j]),
        cap.counts==Seq::new(10,|i:int| capped(c,i)),
        actual.counts==Seq::new(10,|i:int| if i<7 {peak(rows,channel(i))} else {replication(c,i)}),
        cap.den>0,actual.den>0,cap.nums.len()==actual.nums.len(),
        forall|i:int| 0<=i<actual.nums.len() ==> (#[trigger] actual.nums[i])*cap.den<=cap.nums[i]*actual.den,
        packet_math::wf(terms,10,actual.nums.len()),
        weight(rows,true)*actual.den<=weight(rows,false)*actual.numerator(terms),
    ensures weight(rows,true)<=packet_math::epsilon(weight(rows,false),cap.numerator(terms),cap.den)<=weight(rows,false),
{
    population::<G,P,H>(c,rows,0);
    assert forall|i:int| 0<=i<actual.counts.len() implies (#[trigger] actual.counts[i])<=cap.counts[i] by {
        if i<7 { population::<G,P,H>(c,rows,i); }
    }
    auth_tickets::failure_mass(terms,actual,cap,weight(rows,true),weight(rows,false));
}
}
