// The same four production branches call one live source and append its returned boolean.
verus! {
pub open spec fn effective(s:Seq<Option<bool>>)->Seq<bool>{Seq::new(s.len(),|i:int|s[i]!=Some(false))}
fn live_meter<S:NextPoll>(q:&mut Polls<S>,calls:&mut Ghost<Seq<bool>>,bound:Ghost<int>)->(b:bool)
    requires old(q).valid(),old(q).state()==Phase::Active,old(calls)@==effective(old(q).seen()),
        clear_polls(old(calls)@),old(calls)@.len()<bound@,
    ensures final(q).follows(*old(q)),b==(final(q).state()!=Phase::Active),
        final(calls)@==effective(final(q).seen()),final(calls)@==old(calls)@.push(b),
        clear_polls(final(calls)@)==!b,final(calls)@.drop_last()==old(calls)@,final(calls)@.last()==b,
{
    let b=q.poll();
    proof {
        *calls=Ghost(calls@.push(b));
        assert(calls@ =~= effective(q.seen()));
        assert(calls@.drop_last() =~= old(calls)@);
        if !b {assert forall|i:int| 0<=i<calls@.len() implies !#[trigger] calls@[i] by {
            if i<old(calls)@.len(){assert(calls@[i]==old(calls)@[i]);}
        }}else{assert(calls@[old(calls)@.len() as int]);}
    }
    b
}
}
