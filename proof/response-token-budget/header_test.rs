//! Acceptance of a fixed public header test under the one-token sizing policy.
use crate::{full_record, singleton::Support};
use committed_application as committed;
use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application as real;
use real::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

/// The environment nominates its expected body length before either sample.
pub fn accepts(bytes:&[u8], expected:u32)->(yes:bool)
    requires expected<=61440,
    ensures yes==(bytes@==full_record::header(expected)),
{
    let k=expected+26;
    let yes=bytes.len()==4 && bytes[0]==(k>>24) as u8 && bytes[1]==(k>>16) as u8
        && bytes[2]==(k>>8) as u8 && bytes[3]==k as u8;
    proof { if yes { assert(bytes@ =~= full_record::header(expected)); } }
    yes
}

pub fn real_test<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,
    P:real::PrivatePort<Selected<'a,X,F>>>(
    app:&mut real::Sessions<'p,C,G,R,Selected<'a,X,F>,P>,
    journal:&mut real::response_cut_observer::Journal<Selected<'a,X,F>>,
    socket:usize,enabled:bool,poll:Option<usize>,deadlines:&mut real::Deadlines,
    support:&Support,cap:u32,word:u16,expected:u32,
)->(out:(bool,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,expected<=61440,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let row=final(journal).rows().last();
        let held=old(app).pending(socket).unwrap();
        &&& final(journal).rows()==old(journal).rows().push(row)
        &&& row.socket==socket && row.count==Some(4usize) && row.poll==poll
        &&& out.1==row.reply.is_some() && out.0==(row.bytes==full_record::header(expected))
        &&& out.0==(row.initial_header() && held.bytes().skip(10).len()==expected)
    }),
{
    let ghost held=app.pending(socket).unwrap();
    let (result,bytes,private)=full_record::real_sample(app,journal,socket,enabled,poll,deadlines,support,cap,word);
    let yes=accepts(&bytes,expected);
    proof {
        if result==Some(real::Outcome::Published) {
            let row=journal.rows().last();
            let w=row.work.unwrap();
            let r=w.response().unwrap();
            assert(row.valid::<C>());
            assert(r.valid(w.order(),w.grant().unwrap()));
            assert(held.valid(w.order().request(),w.order().ep().response));
            assert(held.bytes().skip(10).len()<=61440);
            full_record::header_injective(held.bytes().skip(10).len() as u32,expected);
        }
    }
    (yes,private)
}

pub fn committed_test<'p,C:Primitives,G:RawPort,R:ApplicationRoute,K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>,journal:&mut committed::response_cut_observer::Journal<K>,
    socket:usize,enabled:bool,poll:Option<usize>,support:&Support,cap:u32,word:u16,expected:u32,
)->(out:(bool,bool))
    requires old(app).valid(),old(journal).valid::<C>(),old(app).pending(socket).is_some(),support.valid(),
        old(app).seats()[socket as int].account()->Active_0.order().ep().response==cap,expected<=61440,
    ensures final(app).valid(),final(journal).valid::<C>(),({
        let row=final(journal).rows().last();
        let i=crate::coins::chosen(word,support.eligible(cap) as usize);
        &&& final(journal).rows()==old(journal).rows().push(row)
        &&& row.socket==socket && row.count==Some(4usize) && row.poll==poll
        &&& out.1==row.reply.is_some() && out.0==(row.bytes==full_record::header(expected))
        &&& out.0 ==> support.lengths()[i as int]==expected
    }),
{
    let (_,bytes,private)=full_record::coin_sample(app,journal,socket,enabled,poll,support,cap,word);
    let yes=accepts(&bytes,expected);
    proof {
        support.eligible_bounds(cap);
        let i=crate::coins::chosen(word,support.eligible(cap) as usize);
        full_record::header_injective(support.lengths()[i as int],expected);
    }
    (yes,private)
}

/// Integral weight of accepted ideal observations for each public word.
/// A finite conditional law may give each word several different schedules.
pub open spec fn total(accepted:spec_fn(u16)->nat,end:nat)->nat
    recommends end<=65536,
    decreases end,
{
    if end==0 {0} else {total(accepted,(end-1) as nat)+accepted((end-1) as u16)}
}

proof fn bound(accepted:spec_fn(u16)->nat,weight:nat,n:usize,slot:usize,end:nat)
    requires 1<=n<=145,slot<n,end<=65536,
        forall|w:u16| #[trigger] accepted(w)<=weight,
        forall|w:u16| #[trigger] accepted(w)>0 ==> crate::coins::chosen(w,n)==slot,
    ensures total(accepted,end)<=weight*crate::coins::words(end,n,slot),
    decreases end,
{
    if end>0 {
        let i=(end-1) as nat;
        bound(accepted,weight,n,slot,i);
        if crate::coins::chosen(i as u16,n)==slot {
            assert(weight*(crate::coins::words(i,n,slot)+1)==weight*crate::coins::words(i,n,slot)+weight)
                by(nonlinear_arith);
        }
    }
}

/// The schedules may depend arbitrarily on the word, including withholding.
/// The population uses equal total weight per word. Only its accepted mass
/// is supplied here, bounded by that total. The source population is separate.
pub proof fn ideal_ceiling(s:&Support,cap:u32,slot:usize,accepted:spec_fn(u16)->nat,weight:nat)
    requires s.valid(),slot<s.eligible(cap),
        forall|w:u16| #[trigger] accepted(w)<=weight,
        forall|w:u16| #[trigger] accepted(w)>0 ==>
            s.lengths()[crate::coins::chosen(w,s.eligible(cap) as usize) as int]==s.lengths()[slot as int],
    ensures ({
        let n=s.eligible(cap);
        &&& total(accepted,65536)<=weight*(65536nat/n+(if slot<65536nat%n {1nat} else {0nat}))
        &&& n==93 ==> total(accepted,65536)<=weight*705
    }),
{
    s.eligible_bounds(cap);
    let n=s.eligible(cap) as usize;
    assert forall|w:u16| #[trigger] accepted(w)>0 implies crate::coins::chosen(w,n)==slot by {
        let j=crate::coins::chosen(w,n);
        if j<slot {assert(s.lengths()[j as int]<s.lengths()[slot as int]);}
        if j>slot {assert(s.lengths()[j as int]>s.lengths()[slot as int]);}
    }
    bound(accepted,weight,n,slot,65536);
    crate::coins::exact(n,slot);
    if n==93 {
        assert(65536nat/93==704 && 65536nat%93==64) by(compute);
        assert(weight*704<=weight*705) by(nonlinear_arith);
    }
}

}
