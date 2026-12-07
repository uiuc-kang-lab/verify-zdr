// A returned ordinary ledger or an actual stopped prefix can witness a row's resources.
verus! {
pub open spec fn prefix_source<G:TrafficOracle,P:PublicProjection,H:Digest>(cfg:Config,row:Observation) -> bool
    where G::Reply:SecondReply
{
    from_scheduler::<G,P,H>(cfg,row) || exists|x:pending::Open,k:nat|
        x.qualified() && k<=2*x.done.len()+1 && #[trigger] pending::prefix_issued(x,k)==row.calls
        && x.epochs==cfg.epochs && x.attempts==cfg.attempts
        && (x.permit matches Some(t) && t.limits==cfg.quotas && t.horizon==cfg.commands)
}

pub proof fn mixed_population<G:TrafficOracle,P:PublicProjection,H:Digest>(
    cfg:Config, rows:Seq<Observation>, i:int,
) where G::Reply:SecondReply
    requires 0<=i<7, forall|j:int| 0<=j<rows.len() && (#[trigger] rows[j]).weight>0 ==>
        prefix_source::<G,P,H>(cfg,rows[j]),
    ensures peak(rows,channel(i))<=capped(cfg,i), weight(rows,true)<=weight(rows,false),
    decreases rows.len(),
{
    if rows.len()>0 {
        let rest=rows.drop_last();
        assert forall|j:int| 0<=j<rest.len() && (#[trigger] rest[j]).weight>0
            implies prefix_source::<G,P,H>(cfg,rest[j]) by { assert(rest[j]==rows[j]); }
        mixed_population::<G,P,H>(cfg,rest,i);
        let r=rows.last();
        if r.weight>0 {
            assert(r==rows[rows.len()-1]);
            assert(prefix_source::<G,P,H>(cfg,r));
            if from_scheduler::<G,P,H>(cfg,r) {
                let singleton=Seq::<Observation>::empty().push(r);
                assert forall|j:int| 0<=j<singleton.len() && (#[trigger] singleton[j]).weight>0
                    implies from_scheduler::<G,P,H>(cfg,singleton[j]) by { assert(singleton[j]==r); }
                population::<G,P,H>(cfg,singleton,i);
                assert(singleton.drop_last() =~= Seq::<Observation>::empty());
            } else {
                let (x,k)=choose|x:pending::Open,k:nat| x.qualified() && k<=2*x.done.len()+1
                    && #[trigger] pending::prefix_issued(x,k)==r.calls && x.epochs==cfg.epochs && x.attempts==cfg.attempts
                    && (x.permit matches Some(t) && t.limits==cfg.quotas && t.horizon==cfg.commands);
                let ch=channel(i);
                pending::prefix(x,k,ch);
                assert(first::flight_history::ordinal(ch)==i);
                count_length(r.calls,ch);
            }
        }
    }
}

pub proof fn mixed_authentication_mass<G:TrafficOracle,P:PublicProjection,H:Digest>(
    cfg:Config, rows:Seq<Observation>, terms:Seq<packet_math::Term>,
    actual:packet_math::Assignment, cap:packet_math::Assignment,
) where G::Reply:SecondReply
    requires weight(rows,false)>0,
        forall|j:int| 0<=j<rows.len() && (#[trigger] rows[j]).weight>0 ==> prefix_source::<G,P,H>(cfg,rows[j]),
        cap.counts==Seq::new(10,|i:int| capped(cfg,i)),
        actual.counts==Seq::new(10,|i:int| if i<7 {peak(rows,channel(i))} else {replication(cfg,i)}),
        cap.den>0,actual.den>0,cap.nums.len()==actual.nums.len(),
        forall|i:int| 0<=i<actual.nums.len() ==> (#[trigger] actual.nums[i])*cap.den<=cap.nums[i]*actual.den,
        packet_math::wf(terms,10,actual.nums.len()),
        weight(rows,true)*actual.den<=weight(rows,false)*actual.numerator(terms),
    ensures weight(rows,true)<=packet_math::epsilon(weight(rows,false),cap.numerator(terms),cap.den)<=weight(rows,false),
{
    mixed_population::<G,P,H>(cfg,rows,0);
    assert forall|i:int| 0<=i<actual.counts.len() implies (#[trigger] actual.counts[i])<=cap.counts[i] by {
        if i<7 { mixed_population::<G,P,H>(cfg,rows,i); }
    }
    auth_tickets::failure_mass(terms,actual,cap,weight(rows,true),weight(rows,false));
}
}
