use crate::offer_verifier_queries as q;

verus! {
fn verify_link_observed<P:Primitives>(p:&P,parent:&[u8],pp:&Profile,child:&[u8],cp:&Profile,log:&mut Ghost<Seq<q::Query>>)->(ok:bool)
    requires certificate_profile(parent@,*pp),certificate_profile(child@,*cp),
        profile_spans(parent@,*pp),profile_spans(child@,*cp),
    ensures ok ==> link(p,parent@,*pp,child@,*cp),
        final(log)@==old(log)@ || final(log)@==old(log)@.push(q::query(p,false,q::edge(parent@,*pp,child@,*cp))),
        q::actual_rows(p,old(log)@) ==> q::actual_rows(p,final(log)@),
        ok ==> final(log)@==old(log)@.push(q::query(p,false,q::edge(parent@,*pp,child@,*cp))),
        q::all_yes(old(log)@) ==> q::passed_before_last(final(log)@) && (ok ==> q::all_yes(final(log)@)),
{
    if !equal(&parent[pp.fields.subject.start..pp.fields.subject.end],&child[cp.fields.issuer.start..cp.fields.issuer.end]) {return false;}
    if let Some(a)=cp.extensions.aki {
        let s=match pp.extensions.ski {Some(s)=>s,None=>return false};
        if !equal(a.contents(child),s.contents(parent)) {return false;}
    }
    let mut raw:Ghost<Seq<u8>>=Ghost(Seq::empty());
    let digest=match q::hash_input(p,&child[cp.certificate.tbs.start..cp.certificate.tbs.end],&mut raw) {Some(d)=>d,None=>return false};
    let ok=crate::p384_signature::verify_observed(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature,raw,Ghost(false),log);
    proof {
        if q::all_yes(old(log)@) {q::last_answer(old(log)@,log@,
            q::query(p,false,q::edge(parent@,*pp,child@,*cp)),ok);}
    }
    ok
}

pub fn verify_observed<'a,P:Primitives>(p:&P,root:&[u8],leaf_der:&'a [u8],chain:&Vec<&[u8]>,now:u64,
    log:&mut Ghost<Seq<q::Query>>, used:&mut Ghost<Seq<Profile>>)
    ->(out:Result<LeafKey<'a>,Rejection>)
    requires old(log)@.len()==0,old(used)@.len()==0,
    ensures match out {Ok(key)=>certified(p,root@,leaf_der@,chain@.map(|i:int,b:&[u8]| b@),now,key.bytes())
        && crate::p384_signature::point_encoding(key.bytes()),Err(_)=>true},
        q::actual_rows(p,final(log)@), q::passed_before_last(final(log)@), out is Ok ==> q::all_yes(final(log)@),
        q::profiled(q::path_certs(chain@,leaf_der@),final(used)@),
        q::prefix(final(log)@,q::edges(p,q::path_certs(chain@,leaf_der@),final(used)@)),
        final(log)@.len()>0 ==> 1<=chain@.len()<=16 && chain@[0]@==root@,
        match out {Ok(key)=>1<=chain@.len()<=16 && chain@[0]@==root@ &&
                final(used)@.len()==chain@.len()+1 &&
                final(log)@==q::edges(p,q::path_certs(chain@,leaf_der@),final(used)@) &&
                key.bytes()==point_bytes(leaf_der@,final(used)@.last()), Err(_)=>true},
{
    let ghost cs=q::path_certs(chain@,leaf_der@);
    proof {assert(log@ =~= Seq::<q::Query>::empty());}
    if chain.len()==0 {return Err(Rejection::Empty);}
    if chain.len()>16 {return Err(Rejection::TooLong);}
    if !equal(chain[0],root) {return Err(Rejection::Root);}
    let mut profiles=Vec::<Profile>::new();let mut i=0usize;
    proof {
        assert(used@ =~= profiles@);
        assert(log@ =~= q::edges(p,cs,used@));
    }
    while i<chain.len()
        invariant 0<chain@.len()<=16,chain@[0]@==root@,i<=chain@.len(),profiles@.len()==i,
            forall|j:int| 0<=j<i ==> certificate_profile(#[trigger] chain@[j]@,profiles@[j]) && profile_spans(chain@[j]@,profiles@[j])
                && current(profiles@[j],now) && ca(profiles@[j],chain@.len() as int-j-1),
            forall|j:int| 1<=j<i ==> link(p,chain@[j-1]@,profiles@[j-1],#[trigger] chain@[j]@,profiles@[j]),
            q::actual_rows(p,log@),q::all_yes(log@),q::passed_before_last(log@),
            used@==profiles@, q::profiled(cs,used@),log@==q::edges(p,cs,used@),
            q::prefix(log@,q::edges(p,cs,used@)),cs==q::path_certs(chain@,leaf_der@),
        decreases chain.len()-i,
    {
        let cp=match profile(chain[i]) {Some(cp)=>cp,None=>return Err(Rejection::Profile)};
        if now<cp.not_before || now>cp.not_after {return Err(Rejection::Time);}
        if !cp.extensions.basic.ca || cp.extensions.usage/4%2!=1 {return Err(Rejection::Ca);}
        if (cp.extensions.basic.maximum as usize)<chain.len()-i-1 {return Err(Rejection::PathLength);}
        proof {
            q::add_profile(p,cs,used@,cp);
            *used=Ghost(used@.push(cp));
            assert(cs[i as int]==chain@[i as int]@);
            if i>0 {
                assert(cs[i-1]==chain@[i-1]@);
                assert(q::edges(p,cs,used@)==log@.push(q::query(p,false,
                    q::edge(chain@[i-1]@,profiles@[i-1],chain@[i as int]@,cp))));
            } else {assert(q::edges(p,cs,used@) =~= log@);}
            assert(q::prefix(log@,q::edges(p,cs,used@)));
        }
        if i>0 && !verify_link_observed(p,chain[i-1],&profiles[i-1],chain[i],&cp,log) {return Err(Rejection::Link);}
        profiles.push(cp);i+=1;
    }
    let lp=match profile(leaf_der) {Some(lp)=>lp,None=>return Err(Rejection::Profile)};
    if now<lp.not_before || now>lp.not_after {return Err(Rejection::Time);}
    if lp.extensions.basic.ca || lp.extensions.usage%256/128!=1 || lp.extensions.usage%8>=2 {return Err(Rejection::Leaf);}
    let last=chain.len()-1;
    proof {
        q::add_profile(p,cs,used@,lp);
        *used=Ghost(used@.push(lp));
        assert(cs[last as int]==chain@[last as int]@);
        assert(cs[chain.len() as int]==leaf_der@);
        assert(q::edges(p,cs,used@)==log@.push(q::query(p,false,
            q::edge(chain@[last as int]@,profiles@[last as int],leaf_der@,lp))));
        assert(q::prefix(log@,q::edges(p,cs,used@)));
    }
    if !verify_link_observed(p,chain[last],&profiles[last],leaf_der,&lp,log) {return Err(Rejection::Link);}
    let key=LeafKey{point:&leaf_der[lp.point.content+1..lp.point.end]};
    proof {
        let cs=chain@.map(|i:int,b:&[u8]| b@);
        assert(chain_profiles(p,root@,cs,now,profiles@));
        assert(chain_profiles(p,root@,cs,now,profiles@) && certificate_profile(leaf_der@,lp)
            && current(lp,now) && leaf(lp) && link(p,cs.last(),profiles@.last(),leaf_der@,lp)
            && key.bytes()==point_bytes(leaf_der@,lp));
    }
    Ok(key)
}
}
