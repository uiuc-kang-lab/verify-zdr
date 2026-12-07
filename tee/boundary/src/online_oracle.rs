//! A finite interactive realization of the monitored signing/verification and hash game.
use vstd::prelude::*;
use crate::{binding_game::{self as game,Call,Hash256,Verify},binding_monitor::{self as mon,Archive,Query,Raw},
    finite_oracle::{self as dist,Choice,Law},signed_origin::Signing};
verus! {
pub type Bytes=Seq<u8>;
pub struct Algorithms {
    pub pk:spec_fn(Bytes)->Bytes, pub h384:spec_fn(Bytes,Bytes)->[u8;48],pub h256:spec_fn(Bytes,Bytes)->[u8;32],
    pub sign:spec_fn(Bytes,[u8;48],Bytes)->Bytes,pub verify:spec_fn(Bytes,[u8;48],Bytes)->bool,
}
pub struct Keys {pub family384:Bytes,pub family256:Bytes}
pub struct Limits {pub leaves:nat,pub issues:nat,pub verifies:nat,pub comparisons:nat}
pub enum Op {Open,Sign(nat,Bytes,Bytes,nat),Check(nat,Bytes,Bytes),Compare(Bytes,Bytes),Stop}
pub enum Answer {Opened(nat,Bytes),Signed(Bytes),Checked(nat,bool),Compared(bool),Refused}
pub struct Slot {pub secret:Bytes,pub issues:nat,pub checks:nat}
pub struct State {pub slots:Seq<Slot>,pub signs:Seq<Signing>,pub calls:Seq<Call>,pub view:Seq<Answer>,pub pairs:nat}
pub type Adversary = spec_fn(Keys,Seq<Answer>)->Op;
pub open spec fn initial()->State {State {slots:Seq::empty(),signs:Seq::empty(),calls:Seq::empty(),view:Seq::empty(),pairs:0}}
pub open spec fn curve(f:Algorithms,k:Keys)->Verify { |leaf:Bytes,msg:Bytes,sig:Bytes| (f.verify)(leaf,(f.h384)(k.family384,msg),sig) }
pub open spec fn hash(f:Algorithms,k:Keys)->Hash256 { |msg:Bytes| (f.h256)(k.family256,msg) }
pub open spec fn archive(s:State)->Archive {Archive {leaves:game::tables(s.calls).keys,signs:s.signs}}
pub open spec fn slot_ok(f:Algorithms,b:Limits,s:State,i:int)->bool {
    s.slots[i].issues<=b.issues && s.slots[i].checks<=b.verifies
        && game::tables(s.calls).keys.contains((f.pk)(s.slots[i].secret))
}
pub open spec fn log_ok(s:State,q:Raw)->bool {
    mon::prior(archive(s),q)==game::tables(s.calls).signed.contains((q.leaf,q.input))
}
pub open spec fn legal(f:Algorithms,b:Limits,s:State)->bool {
    &&& s.slots.len()<=b.leaves && s.pairs<=b.comparisons
    &&& forall|i:int| 0<=i<s.slots.len() ==> #[trigger] slot_ok(f,b,s,i)
    &&& forall|q:Raw| #[trigger] log_ok(s,q)

}
pub open spec fn refused(s:State)->State {
    State {slots:s.slots,signs:s.signs,calls:s.calls,view:s.view.push(Answer::Refused),pairs:s.pairs}
}
pub open spec fn action(f:Algorithms,k:Keys,b:Limits,s:State,op:Op)->Choice<State,Bytes,Bytes> {
    match op {
        Op::Stop=>Choice::Determined(s),
        Op::Open=>if s.slots.len()>=b.leaves {Choice::Determined(refused(s))} else {Choice::Leaf(|seed:Bytes|{
            let key=(f.pk)(seed);State {slots:s.slots.push(Slot {secret:seed,issues:0,checks:0}),
                signs:s.signs,calls:s.calls.push(Call::Leaf(key)),view:s.view.push(Answer::Opened(s.slots.len(),key)),pairs:s.pairs}
        })},
        Op::Sign(idx,raw,payload,epoch)=>if idx>=s.slots.len() || s.slots[idx as int].issues>=b.issues {
            Choice::Determined(refused(s))
        }else{Choice::Signature(|coin:Bytes|{
            let old=s.slots[idx as int];let key=(f.pk)(old.secret);
            let sig=(f.sign)(old.secret,(f.h384)(k.family384,raw),coin);
            State {slots:s.slots.update(idx as int,Slot {secret:old.secret,issues:old.issues+1,checks:old.checks}),
                signs:s.signs.push(Signing {leaf:key,input:raw,payload,epoch}),calls:s.calls.push(Call::Sign(key,raw)),
                view:s.view.push(Answer::Signed(sig)),pairs:s.pairs}
        })},
        Op::Check(idx,msg,sig)=>if idx>=s.slots.len() || s.slots[idx as int].checks>=b.verifies {
            Choice::Determined(refused(s))
        }else{
            let old=s.slots[idx as int];let key=(f.pk)(old.secret);let t=game::tables(s.calls);
            let q=Query::Verify(Raw {leaf:key,input:msg,signature:sig});
            Choice::Determined(State {slots:s.slots.update(idx as int,Slot {secret:old.secret,issues:old.issues,checks:old.checks+1}),
                signs:s.signs,calls:s.calls.push(Call::Submit(q)),view:s.view.push(Answer::Checked(idx,curve(f,k)(key,msg,sig)
                    && t.signed.contains((key,msg)))),pairs:s.pairs})
        },
        Op::Compare(x,y)=>if s.pairs>=b.comparisons {Choice::Determined(refused(s))} else {
            let q=Query::Compare(x,y);let bad=x!=y && hash(f,k)(x)@==hash(f,k)(y)@;
            Choice::Determined(State {slots:s.slots,signs:s.signs,calls:s.calls.push(Call::Submit(q)),
                view:s.view.push(Answer::Compared(bad)),pairs:s.pairs+1})
        },
    }
}
pub open spec fn driver(f:Algorithms,k:Keys,b:Limits,d:Adversary)->spec_fn(State)->Choice<State,Bytes,Bytes> {
    |s:State| action(f,k,b,s,d(k,s.view))
}
proof fn same_prior(a:Archive,b:Archive,q:Raw)
    requires a.signs==b.signs,
    ensures mon::prior(a,q)==mon::prior(b,q),
{
    if mon::prior(a,q) {let i=choose|i:int| 0<=i<a.signs.len() && a.signs[i].leaf==q.leaf && a.signs[i].input==q.input;assert(b.signs[i]==a.signs[i]);}
    if mon::prior(b,q) {let i=choose|i:int| 0<=i<b.signs.len() && b.signs[i].leaf==q.leaf && b.signs[i].input==q.input;assert(b.signs[i]==a.signs[i]);}
}
proof fn saved(a:Archive,b:Archive,r:Signing,q:Raw)
    requires b.signs==a.signs.push(r),
    ensures mon::prior(b,q)==(mon::prior(a,q)||(r.leaf==q.leaf && r.input==q.input)),
{
    if mon::prior(b,q) {
        let i=choose|i:int| 0<=i<b.signs.len() && b.signs[i].leaf==q.leaf && b.signs[i].input==q.input;
        if i<a.signs.len() {assert(b.signs[i]==a.signs[i]);}
    }
    if mon::prior(a,q) {
        let i=choose|i:int| 0<=i<a.signs.len() && a.signs[i].leaf==q.leaf && a.signs[i].input==q.input;
        assert(b.signs[i]==a.signs[i]);
    }
    assert(b.signs[a.signs.len() as int]==r);
}
proof fn log_step(c:Seq<Call>,x:Call)
    ensures game::tables(c.push(x))==match x {
        Call::Leaf(k)=>game::Tables {keys:game::tables(c).keys.insert(k),signed:game::tables(c).signed},
        Call::Sign(k,b)=>game::Tables {keys:game::tables(c).keys,
            signed:if game::tables(c).keys.contains(k) {game::tables(c).signed.insert((k,b))}else{game::tables(c).signed}},
        Call::Submit(_)=>game::tables(c),
    },
{assert(c.push(x).drop_last() =~= c);assert(c.push(x).last()==x);}
pub proof fn initial_legal(f:Algorithms,b:Limits)
    ensures legal(f,b,initial()),
{}
pub proof fn preserves(f:Algorithms,k:Keys,b:Limits,s:State,op:Op,l:Bytes,r:Bytes)
    requires legal(f,b,s),
    ensures legal(f,b,dist::advance(action(f,k,b,s,op),l,r)),
{
    let next=dist::advance(action(f,k,b,s,op),l,r);
    if next.calls.len()>s.calls.len() {
        assert(next.calls.drop_last() =~= s.calls);assert(next.calls =~= s.calls.push(next.calls.last()));
        log_step(s.calls,next.calls.last());
    }
    assert forall|q:Raw| #[trigger] log_ok(next,q) by {
        assert(log_ok(s,q));
        assert(mon::prior(archive(s),q)==game::tables(s.calls).signed.contains((q.leaf,q.input)));
        match op {
            Op::Sign(i,raw,payload,epoch)=>if i<s.slots.len() && s.slots[i as int].issues<b.issues {
                let pk=(f.pk)(s.slots[i as int].secret);let rec=Signing {leaf:pk,input:raw,payload,epoch};
                assert(slot_ok(f,b,s,i as int));assert(game::tables(s.calls).keys.contains(pk));
                assert(next.calls.last()==Call::Sign(pk,raw));assert(next.signs==s.signs.push(rec));
                assert(game::tables(next.calls).signed==game::tables(s.calls).signed.insert((pk,raw)));
                saved(archive(s),archive(next),rec,q);
            },
            Op::Open=>if s.slots.len()<b.leaves {assert(next.calls.last()==Call::Leaf((f.pk)(l)));},
            Op::Check(i,msg,sig)=>if i<s.slots.len() && s.slots[i as int].checks<b.verifies {assert(next.calls.last() is Submit);},
            Op::Compare(_,_)=>if s.pairs<b.comparisons {assert(next.calls.last() is Submit);},
            Op::Stop=>{},
        }
        if next.signs==s.signs {same_prior(archive(s),archive(next),q);}
    }
    assert forall|i:int| 0<=i<next.slots.len() implies #[trigger] slot_ok(f,b,next,i) by {
        if i<s.slots.len() {assert(slot_ok(f,b,s,i));}
    }
    assert(next.slots.len()<=b.leaves && next.pairs<=b.comparisons);
    assert(legal(f,b,next));

}
pub proof fn adaptive_game_marginal(ls:Law<Bytes>,rs:Law<Bytes>,f:Algorithms,k:Keys,b:Limits,d:Adversary,
    rounds:nat,observe:spec_fn(Seq<Answer>,bool)->bool)
    ensures ({
        let machine=driver(f,k,b,d);
        let test=|s:State| if observe(s.view,game::lost(s.calls,curve(f,k),hash(f,k))) {1nat} else {0nat};
        dist::run(true,ls,rs,machine,rounds,test)(initial())==dist::run(false,ls,rs,machine,rounds,test)(initial())
    }),
{
    let test=|s:State| if observe(s.view,game::lost(s.calls,curve(f,k),hash(f,k))) {1nat} else {0nat};
    dist::marginal(ls,rs,driver(f,k,b,d),rounds,test);
}

/// The public channel receives the actual generated key and the signature
/// over the chosen raw input. Caller-supplied epoch metadata stays in the archive.
pub proof fn open_channel(f:Algorithms,k:Keys,b:Limits,s:State,seed:Bytes,unused:Bytes)
    requires s.slots.len()<b.leaves,
    ensures ({let c=action(f,k,b,s,Op::Open);let t=dist::advance(c,seed,unused);let pubkey=(f.pk)(seed);
        c is Leaf && t.slots.last().secret==seed && t.calls==s.calls.push(Call::Leaf(pubkey))
            && t.view==s.view.push(Answer::Opened(s.slots.len(),pubkey))}),
{}
pub proof fn signing_channel(f:Algorithms,k:Keys,b:Limits,s:State,i:nat,raw:Bytes,payload:Bytes,epoch:nat,coin:Bytes,unused:Bytes)
    requires i<s.slots.len(),s.slots[i as int].issues<b.issues,
    ensures ({let old=s.slots[i as int];let pk=(f.pk)(old.secret);
        let c=action(f,k,b,s,Op::Sign(i,raw,payload,epoch));let t=dist::advance(c,unused,coin);
        c is Signature && t.calls==s.calls.push(Call::Sign(pk,raw)) && t.signs==s.signs.push(Signing {leaf:pk,input:raw,payload,epoch})
            && t.view==s.view.push(Answer::Signed((f.sign)(old.secret,(f.h384)(k.family384,raw),coin)))
            && t.slots[i as int].issues==old.issues+1}),
{}

pub proof fn check_channel(f:Algorithms,k:Keys,b:Limits,s:State,i:nat,msg:Bytes,sig:Bytes,l:Bytes,r:Bytes)
    requires legal(f,b,s),i<s.slots.len(),s.slots[i as int].checks<b.verifies,
    ensures ({let pk=(f.pk)(s.slots[i as int].secret);let q=Query::Verify(Raw {leaf:pk,input:msg,signature:sig});
        let c=action(f,k,b,s,Op::Check(i,msg,sig));let t=dist::advance(c,l,r);
        let ok=curve(f,k)(pk,msg,sig);let asked=game::tables(s.calls).signed.contains((pk,msg));
        &&& c is Determined && t.view==s.view.push(Answer::Checked(i,ok && asked))
        &&& t.calls==s.calls.push(Call::Submit(q))
        &&& game::alarm(game::tables(s.calls),q,curve(f,k),hash(f,k))==(ok && !asked)}),
{assert(slot_ok(f,b,s,i as int));}
pub proof fn comparison_channel(f:Algorithms,k:Keys,b:Limits,s:State,x:Bytes,y:Bytes,l:Bytes,r:Bytes)
    requires s.pairs<b.comparisons,
    ensures ({let c=action(f,k,b,s,Op::Compare(x,y));let t=dist::advance(c,l,r);let q=Query::Compare(x,y);
        let loss=x!=y && hash(f,k)(x)@==hash(f,k)(y)@;
        &&& c is Determined && t.view==s.view.push(Answer::Compared(loss))
        &&& t.calls==s.calls.push(Call::Submit(q)) && game::alarm(game::tables(s.calls),q,curve(f,k),hash(f,k))==loss}),
{}
}
