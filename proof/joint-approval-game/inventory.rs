use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{advantage, binding_game as game, joint_charge, policy, probe::{Journal,Port,Submission}};

verus! {

// Preserve signing order, including duplicates. Optional analytical deduplication
// may use any shorter sequence covering the same signed tuples.
pub open spec fn messages(calls:Seq<game::Call>)->Seq<Seq<u8>> decreases calls.len() {
    if calls.len()==0 {Seq::empty()} else {
        let prior=messages(calls.drop_last());
        match calls.last() {
            game::Call::Sign(_,m) if advantage::tagged(m)=>prior.push(m),
            _=>prior,
        }
    }
}

pub proof fn covers(calls:Seq<game::Call>)
    ensures joint_charge::complete(calls,messages(calls)),messages(calls).len()<=calls.len(),
    decreases calls.len(),
{
    if calls.len()>0 {
        let prev=calls.drop_last();covers(prev);
        assert forall|k:Seq<u8>,m:Seq<u8>| (#[trigger]game::tables(calls).signed.contains((k,m))) &&
            advantage::tagged(m) implies messages(calls).contains(m) by {
            match calls.last() {
                game::Call::Sign(key,msg) if advantage::tagged(msg)=>{
                    assert(messages(calls)==messages(prev).push(msg));
                    if game::tables(prev).signed.contains((k,m)) {
                        assert(messages(prev).contains(m));
                        let i=choose|i:int|0<=i<messages(prev).len() && messages(prev)[i]==m;
                        assert(messages(calls)[i]==m);
                    } else {
                        assert(m==msg);
                        assert(messages(calls)[messages(prev).len() as int]==m);
                    }
                }
                _=>{assert(game::tables(prev).signed.contains((k,m)));assert(messages(prev).contains(m));}
            }
        }
    }
}

pub open spec fn view(v:Seq<Vec<u8>>)->Seq<Seq<u8>> {v.map(|_,x:Vec<u8>|x@)}

pub fn capture(j:&Journal)->(inventory:Vec<Vec<u8>>)
    ensures view(inventory@)==messages(j.calls()), joint_charge::complete(j.calls(),view(inventory@)),
{
    let records=j.emitted();
    let mut out=Vec::<Vec<u8>>::new();
    let mut i:usize=0;
    while i<records.len()
        invariant i<=records.len(),view(out@)==messages(j.calls().take(i as int)),
            records@.map(|_,e:Submission|e.call())==j.calls(),
        decreases records.len()-i,
    {
        let ghost old=out@;let ghost prefix=j.calls().take(i as int);
        if let Submission::Sign(_,m)=&records[i] {
            let tag=[132u8,106,83,105,103,110,97,116,117,114,101,49,68,161,1,56,34,64];
            proof{assert(tag@ =~= advantage::report_prefix());}
            let is_report=if m.len()>=18 {
                let head=&m[..18];proof {assert(head@ =~= m@.take(18));}
                policy::same_bytes(head,&tag)
            } else { false };
            proof{assert(is_report==advantage::tagged(m@));}
            if is_report {
                let mut value=Vec::new();value.extend_from_slice(m);out.push(value);
            }
        }
        proof {
            let now=j.calls().take(i as int+1);
            assert(prefix =~= now.drop_last());
            assert(now.last()==records@[i as int].call());
            match records@[i as int] {Submission::Sign(_,m) if advantage::tagged(m@)=>{assert(out@.last()@==m@);},_=>{assert(out@==old);}}
            if out@.len()>old.len() {
                assert(view(out@) =~= view(old).push(out@.last()@));
            }
        }
        i+=1;
    }
    proof {assert(j.calls().take(i as int) =~= j.calls());covers(j.calls());}
    out
}
}
