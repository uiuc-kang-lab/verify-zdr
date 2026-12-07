// Included inside header_deadline after the optimum theorem.
verus! {
pub struct Observation {
    pub chunk: Vec<u8>,
    pub tickets: u64,
}

pub open spec fn total(obs:Seq<Observation>) -> nat
    decreases obs.len(),
{
    if obs.len()==0 { 0 } else { total(obs.drop_last()) + obs.last().tickets as nat }
}

pub open spec fn score(obs:Seq<Observation>, offer:Seq<u8>) -> nat
    decreases obs.len(),
{
    if obs.len()==0 { 0 } else {
        let last = obs.last();
        score(obs.drop_last(),offer) + if starts(offer,last.chunk@) { last.tickets as nat } else { 0nat }
    }
}

pub open spec fn starts(value:Seq<u8>, prefix:Seq<u8>) -> bool {
    prefix.len() <= value.len() && value.take(prefix.len() as int) == prefix
}

fn begins(value:&[u8], prefix:&[u8]) -> (r:bool)
    ensures r == starts(value@,prefix@),
{
    if prefix.len() > value.len() { return false; }
    let mut i=0;
    while i<prefix.len()
        invariant i<=prefix.len()<=value.len(), forall|k:int| 0<=k<i ==> value@[k]==#[trigger] prefix@[k],
        decreases prefix.len()-i,
    {
        if prefix[i]!=value[i] {
            assert(value@.take(prefix.len() as int)[i as int]!=prefix@[i as int]);
            return false;
        }
        i+=1;
    }
    assert(value@.take(prefix.len() as int) =~= prefix@);
    true
}

proof fn total_parts(a:Seq<Observation>, b:Seq<Observation>)
    ensures total(a+b)==total(a)+total(b),
    decreases b.len(),
{
    if b.len()==0 { assert(a+b =~= a); } else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        total_parts(a,b.drop_last());
    }
}

fn fits(obs:&[Observation]) -> (ok:bool)
    ensures ok == (total(obs@) <= u64::MAX),
{
    let mut sum=0u64;
    let mut i=0;
    while i<obs.len()
        invariant i<=obs.len(), sum==total(obs@.take(i as int)),
        decreases obs.len()-i,
    {
        proof {
            assert(obs@.take(i as int+1).drop_last() =~= obs@.take(i as int));
            total_parts(obs@.take(i as int+1),obs@.skip(i as int+1));
            assert(obs@.take(i as int+1)+obs@.skip(i as int+1) =~= obs@);
        }
        if obs[i].tickets > u64::MAX-sum { return false; }
        sum+=obs[i].tickets;
        i+=1;
    }
    assert(obs@.take(i as int) =~= obs@);
    true
}

fn score_offer(obs:&[Observation], offer:&[u8]) -> (n:u64)
    requires total(obs@)<=u64::MAX,
    ensures n == score(obs@,offer@),
{
    let mut points=0u64;
    let mut i=0;
    while i<obs.len()
        invariant i<=obs.len(), total(obs@)<=u64::MAX, points==score(obs@.take(i as int),offer@),
            points<=total(obs@.take(i as int)),
        decreases obs.len()-i,
    {
        proof {
            assert(obs@.take(i as int+1).drop_last() =~= obs@.take(i as int));
            total_parts(obs@.take(i as int+1),obs@.skip(i as int+1));
            assert(obs@.take(i as int+1)+obs@.skip(i as int+1) =~= obs@);
        }
        if begins(offer, &obs[i].chunk) { points+=obs[i].tickets; }
        i+=1;
    }
    assert(obs@.take(i as int) =~= obs@);
    points
}

pub open spec fn candidate(prefix:Seq<u8>, body:u32) -> Seq<u8> {
    response_word(body).skip(prefix.len() as int)
}

pub open spec fn listed(bins:Seq<Bin>, bytes:Seq<u8>) -> bool {
    exists|i:int| 0<=i<bins.len() && #[trigger] bins[i].bytes@==bytes
}

proof fn add_label(bins:Seq<Bin>, row:Bin)
    ensures listed(bins.push(row),row.bytes@),
        forall|s:Seq<u8>| #[trigger] listed(bins,s) ==> listed(bins.push(row),s),
{
    let after=bins.push(row);
    assert(after[bins.len() as int].bytes@==row.bytes@);
    assert forall|s:Seq<u8>| #[trigger] listed(bins,s) implies listed(after,s) by {
        let i=choose|i:int| 0<=i<bins.len() && #[trigger] bins[i].bytes@==s;
        assert(after[i].bytes@==s);
    }
}

pub open spec fn from_profile(bins:Seq<Bin>, dom:Domain, obs:Seq<Observation>) -> bool {
    &&& forall|i:int| 0<=i<bins.len() ==> dom.permits(Some(#[trigger] bins[i].bytes@))
        && bins[i].weight==score(obs,bins[i].bytes@)
    &&& forall|s:Seq<u8>| dom.permits(Some(s)) ==> #[trigger] listed(bins,s)
}

proof fn permitted(dom:Domain, body:u32)
    requires body<=dom.cap, starts(response_word(body),dom.prefix),
    ensures dom.permits(Some(candidate(dom.prefix,body))),
{
    let witness=|n:u32| n<=dom.cap && dom.prefix==response_word(n).take(dom.prefix.len() as int)
        && candidate(dom.prefix,body)==response_word(n).skip(dom.prefix.len() as int);
    assert(witness(body));
    assert(exists|n:u32| #[trigger] witness(n));
}

// Prepare once from a public reference profile. A checked sum covers every score.
pub fn prepare(cap:u32, prefix:&[u8], obs:&[Observation]) -> (out:Option<Vec<Bin>>)
    ensures out.is_some() == (cap<=RESPONSE_BODY && prefix.len()<4 && total(obs@)<=u64::MAX),
        out matches Some(bins) ==> from_profile(bins@,Domain{prefix:prefix@,cap},obs@)
            && bins.len()<=cap+1,
{
    if cap>RESPONSE_BODY as u32 || prefix.len()>=4 || !fits(obs) { return None; }
    let ghost dom=Domain{prefix:prefix@,cap};
    let mut bins:Vec<Bin>=Vec::new();
    let mut body=0u32;
    while body<=cap
        invariant cap<=RESPONSE_BODY, body<=cap+1, prefix.len()<4, dom==(Domain{prefix:prefix@,cap}),
            total(obs@)<=u64::MAX, bins.len()<=body,
            forall|i:int| 0<=i<bins.len() ==> dom.permits(Some(#[trigger] bins@[i].bytes@))
                && bins@[i].weight==score(obs@,bins@[i].bytes@),
            forall|v:u32| v<body && starts(response_word(v),prefix@) ==>
                #[trigger] listed(bins@,candidate(prefix@,v)),
        decreases cap+1-body,
    {
        let ghost old_bins=bins@;
        let mut word=[0u8;4];
        offer::write_word(&mut word,0,body+26);
        assert(word@ =~= response_word(body));
        if begins(&word,prefix) {
            let mut bytes:Vec<u8>=Vec::new();
            bytes.extend_from_slice(&word[prefix.len()..]);
            let weight=score_offer(obs,&bytes);
            let row=Bin{bytes,weight};
            proof {
                assert(candidate(prefix@,body)==row.bytes@);
                assert(response_word(body).take(prefix.len() as int)==prefix@);
                permitted(dom,body);
                add_label(bins@,row);
            }
            bins.push(row);
        }
        assert forall|v:u32| v<body+1 && starts(response_word(v),prefix@) implies
            #[trigger] listed(bins@,candidate(prefix@,v)) by {
            if v<body {assert(listed(old_bins,candidate(prefix@,v)));} else {assert(v==body);}
        }
        body+=1;
    }
    assert forall|s:Seq<u8>| dom.permits(Some(s)) implies #[trigger] listed(bins@,s) by {
        let v=choose|v:u32| v<=dom.cap && dom.prefix==#[trigger] response_word(v).take(dom.prefix.len() as int)
            && s==response_word(v).skip(dom.prefix.len() as int);
        assert(starts(response_word(v),prefix@));
        assert(listed(bins@,candidate(prefix@,v)));
    }
    Some(bins)
}

// Sufficient evidence for the public profile, permitting duplicate and zero-weight rows.
pub open spec fn aligned(obs:Seq<Observation>, rows:Law<Attempt>, dom:Domain) -> bool {
    &&& obs.len()==rows.len()
    &&& forall|i:int| 0<=i<obs.len() ==> describes(#[trigger] obs[i],rows[i],dom)
}

pub open spec fn describes(o:Observation, row:(Attempt,nat), dom:Domain) -> bool {
    dom.contains(row.0) && o.tickets==row.1
        && o.chunk@==due(row.0.writer,(row.0.writer.cursor()+row.0.accepted) as int)
}

pub proof fn profile_mass(obs:Seq<Observation>, rows:Law<Attempt>, dom:Domain, offer:Seq<u8>)
    requires aligned(obs,rows,dom),
    ensures score(obs,offer)==hit(rows,Some(offer)),
    decreases obs.len(),
{
    if obs.len()>0 {
        assert forall|i:int| 0<=i<obs.drop_last().len() implies
            describes(#[trigger] obs.drop_last()[i],rows.drop_last()[i],dom) by {assert(describes(obs[i],rows[i],dom));}
        profile_mass(obs.drop_last(),rows.drop_last(),dom,offer);
        let i=obs.len() as int-1;
        let a=rows[i].0;
        assert(describes(obs[i],rows[i],dom));
        assert(dom.contains(a) && obs[i].chunk@==due(a.writer,(a.writer.cursor()+a.accepted) as int));
        assert(obs[i].chunk.len()==a.accepted);
        assert(starts(offer,obs[i].chunk@)==matches(a,Some(offer)));
    }
}

pub proof fn certify(obs:Seq<Observation>, rows:Law<Attempt>, dom:Domain, bins:Seq<Bin>)
    requires aligned(obs,rows,dom), from_profile(bins,dom,obs),
    ensures calibrated(rows,dom,bins),
{
    assert forall|i:int| 0<=i<bins.len() implies dom.permits(Some(bins[i].bytes@))
        && #[trigger] bins[i].weight==hit(rows,Some(bins[i].bytes@)) by {
        profile_mass(obs,rows,dom,bins[i].bytes@);
    }
    assert forall|s: Seq<u8>| dom.permits(Some(s)) && #[trigger] hit(rows,Some(s)) > 0 implies
        exists|i:int| 0<=i<bins.len() && #[trigger] bins[i].bytes@==s by {assert(listed(bins,s));}

}
// Use the output contracts of prepare and publish on the same public input.
pub proof fn prepared_optimum<X>(obs:Seq<Observation>, rows:Law<Attempt>, dom:Domain,
    bins:Seq<Bin>, winner:Option<Seq<u8>>, coins:Law<X>, policy:spec_fn(X)->Option<Seq<u8>>)
    requires aligned(obs,rows,dom), from_profile(bins,dom,obs), selected(bins,winner),
        forall|x:X| dom.permits(#[trigger] policy(x)),
    ensures dom.permits(winner), miss(rows,winner)+hit(rows,winner)==weight(rows),
        weight(coins)*miss(rows,winner) <= expectation(coins,|x:X| miss(rows,policy(x))),
        expectation(coins,|_:X| miss(rows,winner)) == weight(coins)*miss(rows,winner),
{
    certify(obs,rows,dom,bins);
    if let Some(s)=winner {
        let j=choose|i:int| 0<=i<bins.len() && #[trigger] bins[i].bytes@==s
            && forall|k:int| 0<=k<bins.len() ==> #[trigger] bins[k].weight<=bins[i].weight;
        assert(dom.permits(Some(bins[j].bytes@)));
    }
    assert forall|i:int| 0<=i<rows.len() implies dom.contains(#[trigger] rows[i].0) by {
        assert(describes(obs[i],rows[i],dom));
    }
    optimal(rows,dom,bins,winner,coins,policy);
}

}
