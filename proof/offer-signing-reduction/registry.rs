use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, nitro_client::Initiator, offer_qualification as q,
    offer_signing_history as origin, signed_certificate_subject as subject};
use origin::{Check, Entry};

verus! {

pub enum Event<K> {
    Enroll(K),
    Sign(K, Seq<u8>),
    Verify(Check),
}

pub open spec fn enrolled<K>(events:Seq<Event<K>>, before:int, signer:K)->bool {
    exists|j:int| 0<=j<before && #[trigger] events[j]==Event::Enroll(signer)
}
pub open spec fn issued<K>(events:Seq<Event<K>>, before:int, signer:K, message:Seq<u8>)->bool {
    exists|j:int| 0<=j<before && #[trigger] events[j]==Event::Sign(signer,message)
}

// This models the registry's check_raw branch including both byte comparisons.
// Check records carry the exact external signature even for unmonitored keys.
pub open spec fn missing_at<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,events:Seq<Event<K>>,j:int)->bool {
    0<=j<events.len() && match events[j] {
        Event::Verify(c) => origin::checked(p,c) && enrolled(events,j,id(c.key)) && !issued(events,j,id(c.key),c.message),
        _ => false,
    }
}
pub open spec fn registry_bad<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,events:Seq<Event<K>>)->bool {
    exists|j:int| #[trigger] missing_at(p,id,events,j)
}

pub struct Tables<K> {
    pub monitored:Set<K>,
    pub history:Set<(K, Seq<u8>)>,
    pub missing:bool,
}
pub open spec fn step<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,t:Tables<K>,event:Event<K>)->Tables<K> {
    match event {
        Event::Enroll(key) => Tables { monitored:t.monitored.insert(key), ..t },
        Event::Sign(key,m) => Tables { history:t.history.insert((key,m)), ..t },
        Event::Verify(c) => Tables {
            missing:t.missing || (origin::checked(p,c) && t.monitored.contains(id(c.key))
                && !t.history.contains((id(c.key),c.message))), ..t
        },
    }
}
pub open spec fn run<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,es:Seq<Event<K>>)->Tables<K>
    decreases es.len(),
{
    if es.len()==0 { Tables{monitored:Set::empty(),history:Set::empty(),missing:false} }
    else { step(p,id,run(p,id,es.drop_last()),es.last()) }
}

pub proof fn table_correspondence<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,es:Seq<Event<K>>)
    ensures
        forall|key:K| #[trigger] run(p,id,es).monitored.contains(key)==enrolled(es,es.len() as int,key),
        forall|key:K,m:Seq<u8>| #[trigger] run(p,id,es).history.contains((key,m))==issued(es,es.len() as int,key,m),
        run(p,id,es).missing==registry_bad(p,id,es),
    decreases es.len(),
{
    if es.len()>0 {
        let old=es.drop_last();
        let end=old.len() as int;
        let last=es.last();
        table_correspondence(p,id,old);
        assert(end+1==es.len() && es[end]==last);
        assert forall|k:int| 0<=k<end implies es[k]==old[k] by {}
        assert forall|key:K| enrolled(es,es.len() as int,key)==
                (enrolled(old,end,key) || last==Event::Enroll(key)) by {
            if enrolled(es,es.len() as int,key) {
                let k=choose|k:int| 0<=k<es.len() && #[trigger] es[k]==Event::Enroll(key);
                if k<end {assert(old[k]==Event::Enroll(key));}
            }
            if enrolled(old,end,key) {
                let k=choose|k:int| 0<=k<end && #[trigger] old[k]==Event::Enroll(key);
                assert(es[k]==Event::Enroll(key));
            }
        }
        assert forall|key:K,m:Seq<u8>| issued(es,es.len() as int,key,m)==
                (issued(old,end,key,m) || last==Event::Sign(key,m)) by {
            if issued(es,es.len() as int,key,m) {
                let k=choose|k:int| 0<=k<es.len() && #[trigger] es[k]==Event::Sign(key,m);
                if k<end {assert(old[k]==Event::Sign(key,m));}
            }
            if issued(old,end,key,m) {
                let k=choose|k:int| 0<=k<end && #[trigger] old[k]==Event::Sign(key,m);
                assert(es[k]==Event::Sign(key,m));
            }
        }
        assert(old.push(last)==es);
        let append=seq![last];
        assert(old+append =~= es);
        assert forall|j:int| 0<=j<end implies #[trigger] missing_at(p,id,es,j)==missing_at(p,id,old,j) by {
            causal(p,id,old,append,j);
        }
        if let Event::Verify(c)=last {
            assert(enrolled(es,end,id(c.key))==enrolled(old,end,id(c.key)));
            assert(issued(es,end,id(c.key),c.message)==issued(old,end,id(c.key),c.message));
        }
        assert(step(p,id,run(p,id,old),last).missing==(run(p,id,old).missing || missing_at(p,id,es,end))) by {
            match last {
                Event::Verify(c) => {
                    assert(run(p,id,old).monitored.contains(id(c.key))==enrolled(es,end,id(c.key)));
                    assert(run(p,id,old).history.contains((id(c.key),c.message))==issued(es,end,id(c.key),c.message));
                },
                _ => {},
            }
        }
        if registry_bad(p,id,es) {
            let j=choose|j:int| #[trigger] missing_at(p,id,es,j);
            if j<end {assert(missing_at(p,id,old,j)); assert(registry_bad(p,id,old));}
            else {assert(j==end);}
        }
        if registry_bad(p,id,old) {
            let j=choose|j:int| #[trigger] missing_at(p,id,old,j);
            assert(missing_at(p,id,es,j));
            assert(registry_bad(p,id,es));
        }
        if missing_at(p,id,es,end) { assert(registry_bad(p,id,es)); }
        assert(registry_bad(p,id,es)==(registry_bad(p,id,old) || missing_at(p,id,es,end)));
        reveal_with_fuel(run,2);
    } else {assert(!registry_bad(p,id,es));}
}

pub open spec fn embedded<K>(events:Seq<Event<K>>, positions:Seq<int>, calls:Seq<Check>)->bool {
    &&& positions.len()==calls.len()
    &&& forall|i:int| 0<=i<calls.len() ==> 0<=#[trigger] positions[i]<events.len() && events[positions[i]]==Event::Verify(calls[i])
    &&& forall|i:int| 0<=i<calls.len()-1 ==> #[trigger] positions[i]<positions[i+1]
}
pub open spec fn accounted<K>(id:spec_fn(Seq<u8>)->K,events:Seq<Event<K>>,pos:Seq<int>,calls:Seq<Check>,n:int)->bool {
    forall|i:int| 0<=i<n ==> #[trigger] issued(events,pos[i],id(calls[i].key),calls[i].message)
        && enrolled(events,pos[i],id(calls[i].key))
}
pub open spec fn enrollment_gap<K>(id:spec_fn(Seq<u8>)->K,events:Seq<Event<K>>,pos:Seq<int>,calls:Seq<Check>,i:int)->bool {
    &&& 0<=i<calls.len()-1
    &&& accounted(id,events,pos,calls,i+1)
    &&& !enrolled(events,pos[i+1],id(subject::subject_key(calls[i].message)))
}

proof fn follow<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,events:Seq<Event<K>>,pos:Seq<int>,calls:Seq<Check>,i:int)
    requires 0<=i<calls.len(), embedded(events,pos,calls),
        forall|k:int| 0<=k<calls.len() ==> #[trigger] origin::checked(p,calls[k]),
        forall|k:int| 0<=k<calls.len()-1 ==> #[trigger] subject::subject_key(calls[k].message)==calls[k+1].key,
        accounted(id,events,pos,calls,i), enrolled(events,pos[i],id(calls[i].key)),
    ensures accounted(id,events,pos,calls,calls.len() as int) || registry_bad(p,id,events)
        || exists|k:int| #[trigger] enrollment_gap(id,events,pos,calls,k),
    decreases calls.len() as int-i,
{
    let c=calls[i];
    if !issued(events,pos[i],id(c.key),c.message) {
        assert(origin::checked(p,c));
        assert(events[pos[i]]==Event::Verify(c));
        assert(missing_at(p,id,events,pos[i]));
    } else {
        assert(accounted(id,events,pos,calls,i+1));
        if i+1<calls.len() {
            assert(subject::subject_key(c.message)==calls[i+1].key);
            if enrolled(events,pos[i+1],id(calls[i+1].key)) { follow(p,id,events,pos,calls,i+1); }
            else { assert(enrollment_gap(id,events,pos,calls,i)); }
        }
    }
}

// All calls of an accepted offer may have other sessions' calls between them.
// The same bad event serves every offer embedded in this execution.
pub proof fn approved_offer_registry<K,P:att::Primitives,N:Initiator>(a:&q::AtTime<P>,r:&q::Receipt,
    wire:Seq<u8>,pcrs:[[u8;48];3],deployment:[[u8;32];4],
    id:spec_fn(Seq<u8>)->K,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>,
    events:Seq<Event<K>>,pos:Seq<int>,calls:Seq<Check>)
    requires
        origin::offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,Set::empty(),Seq::<Entry<K>>::empty(),0,id,e,v,ps),
        calls==origin::calls(v.cabundle@.map(|_:int,b:&[u8]| b@).push(v.certificate@),ps,e),
        embedded(events,pos,calls),
        enrolled(events,pos[0],id(calls[0].key)),
    ensures accounted(id,events,pos,calls,calls.len() as int) || run(&a.primitives,id,events).missing
        || exists|i:int| #[trigger] enrollment_gap(id,events,pos,calls,i),
{
    follow(&a.primitives,id,events,pos,calls,0);
    table_correspondence(&a.primitives,id,events);
}

// Extend an online prefix by arbitrary later events. Its already reached bad
// index keeps precisely the same outcome, including past enrollment and signing.
pub proof fn causal<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,past:Seq<Event<K>>,later:Seq<Event<K>>,j:int)
    requires 0<=j<past.len(),
    ensures missing_at(p,id,past,j)==missing_at(p,id,past+later,j),
{
    let all=past+later;
    assert forall|k:int| 0<=k<=j implies all[k]==past[k] by {}
    if let Event::Verify(c)=past[j] {
        assert(enrolled(past,j,id(c.key))==enrolled(all,j,id(c.key)));
        assert(issued(past,j,id(c.key),c.message)==issued(all,j,id(c.key),c.message));
    }
}
}
