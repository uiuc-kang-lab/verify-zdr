// Appended within the predecessor's synchronous issue/return module.
verus! {
/// Every later backend entry in this exact public alphabet has this earlier call's return in between.
pub proof fn intervening_return(done:Seq<Return>,open:Option<Call>,i:int,j:int)
    requires 0<=i<j<transcript(done,open).len(),
        transcript(done,open)[i] is Issue, transcript(done,open)[j] is Issue,
    ensures i+1<j, transcript(done,open)[i+1] matches Event::Return(r)
        && (transcript(done,open)[i] matches Event::Issue(c) && c==r.call),
{
    pairs_at(done,i);
    pairs_at(done,j);
    let t=transcript(done,open);
    if let Some(c)=open {
        assert(t==pairs(done).push(Event::Issue(c)));
    }
    assert(i<2*done.len());
    assert(i%2==0);
    assert(i+1<2*done.len());
    pairs_at(done,i+1);
    assert((i+1)/2==i/2);
}

/// A selective observer can retain the first and second visible entries yet also require
/// the first operation to be outstanding across the latter's entry.
pub proof fn overlap_obstruction(done:Seq<Return>,open:Option<Call>,i:int,j:int,a:Call,b:Call)
    requires 0<=i<j<transcript(done,open).len(), transcript(done,open)[i]==Event::Issue(a),
        transcript(done,open)[j]==Event::Issue(b),
    ensures exists|s:int| i<s<j && (#[trigger] transcript(done,open)[s] matches Event::Return(r) && r.call==a),
{
    intervening_return(done,open,i,j);
    assert(transcript(done,open)[i+1] matches Event::Return(r) && r.call==a);
}
}

verus! {
/// For an ordinary returned service step the exact low-level delta is empty, or one
/// addressed Issue followed by the actual returned/silent class from that same invocation.
pub proof fn returned_segment(before:Seq<Return>,after:Seq<Return>)
    requires extends(before,after),
    ensures if before==after {transcript(before,None)==transcript(after,None)}
        else {
            let r=after.last();
            transcript(after,None)==transcript(before,None).push(Event::Issue(r.call)).push(Event::Return(r))
        },
{
    if before!=after {assert(after.drop_last() =~= before);}
}
}
