verus! {
/// Capture the word already returned by the real one-call writer. The caller
/// gives no requested quota and this operation performs no additional write.
pub fn returned_checkpoint<I:Io>(h:Header,out:&I)->(c:Dated)
    requires h.cursor(out.observed()),
    ensures c.valid() && c.header()==h && c.word()==out.observed() && c.k()==h.done(),
{
    let k=h.returned_count();
    Dated{head:h,k,word:Ghost(out.observed())}
}
}
