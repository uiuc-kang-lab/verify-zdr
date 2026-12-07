
// Extension of the pinned verifier_query_bounds module. Its private
// represented lemma locates each global submission in the source invocation.
verus! {
pub proof fn registry_verifier_budget<P:path::Primitives>(
    runs:Seq<Run<P>>, es:Seq<Submitted>, direct:Seq<(nat,nat)>,
    started:nat, extra:nat, raw:nat, sig:nat,
)
    requires runs.len()<=started, direct.len()<=extra,
        forall|i:int| 0<=i<runs.len() ==> #[trigger] source::attempt(&runs[i].primitives,runs[i].root,runs[i].wire,runs[i].log,runs[i].ok)
            && runs[i].cut<=runs[i].log.len() && local(es,i as nat)==runs[i].log.take(runs[i].cut as int),
        forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].attempt<runs.len(),
        forall|i:int| 0<=i<direct.len() ==> #[trigger] direct[i].0<=raw && direct[i].1<=sig,
    ensures es.len()+direct.len()<=17*started+extra,
        budget::volume(charged(es))<=32681*started,
        forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].query.check.message.len()<=16297
            && es[j].query.check.signature.len()==96,
        forall|i:int| 0<=i<direct.len() ==> #[trigger] direct[i].0<=vstd::math::max(16297,raw as int)
            && direct[i].1<=vstd::math::max(96,sig as int),
{
    interleaved_source_budget(runs,es);
    assert forall|j:int| 0<=j<es.len() implies #[trigger] es[j].query.check.message.len()<=16297
        && es[j].query.check.signature.len()==96 by {
        represented(es,j);
        let k=es[j].attempt;
        let r=&runs[k as int];
        assert(source::attempt(&r.primitives,r.root,r.wire,r.log,r.ok));
        let rows=local(es,k);
        let i=choose|i:int| 0<=i<rows.len() && #[trigger] rows[i]==es[j].query;
        assert(r.log[i]==es[j].query);
        assert(source::actual(&r.primitives,r.log[i]));
    }
}

pub open spec fn count_issues(handles:Seq<nat>,idx:nat)->nat decreases handles.len() {
    if handles.len()==0 {0} else {count_issues(handles.drop_last(),idx)+ if handles.last()==idx {1nat} else {0nat}}
}
pub open spec fn sum_caps(caps:Seq<nat>)->nat decreases caps.len() {
    if caps.len()==0 {0} else {sum_caps(caps.drop_last())+caps.last()}
}
pub open spec fn below(handles:Seq<nat>,n:nat)->nat decreases handles.len() {
    if handles.len()==0 {0} else {below(handles.drop_last(),n)+ if handles.last()<n {1nat} else {0nat}}
}
proof fn one_handle(handles:Seq<nat>,index:nat)
    ensures below(handles,index+1)==below(handles,index)+count_issues(handles,index),
        below(handles,0)==0,
    decreases handles.len(),
{
    if handles.len()>0 {one_handle(handles.drop_last(),index);}
}
proof fn sum_handles(handles:Seq<nat>,caps:Seq<nat>)
    requires forall|i:int| 0<=i<caps.len() ==> count_issues(handles,i as nat)<= #[trigger] caps[i],
    ensures below(handles,caps.len())<=sum_caps(caps),
    decreases caps.len(),
{
    if caps.len()==0 {one_handle(handles,0);}
    else {
        let old=caps.drop_last();
        assert forall|i:int| 0<=i<old.len() implies count_issues(handles,i as nat)<= #[trigger] old[i] by {
            assert(old[i]==caps[i]);
        }
        sum_handles(handles,old);
        one_handle(handles,old.len());
        assert(caps[old.len() as int]==caps.last());
    }
}
proof fn all_issued(handles:Seq<nat>,n:nat)
    requires forall|j:int| 0<=j<handles.len() ==> #[trigger] handles[j]<n,
    ensures below(handles,n)==handles.len(), decreases handles.len(),
{
    if handles.len()>0 {
        let old=handles.drop_last();
        assert forall|j:int| 0<=j<old.len() implies #[trigger] old[j]<n by {assert(old[j]==handles[j]);}
        all_issued(old,n);
        assert(handles.last()<n);
    }
}

// Each entry is a sign_raw submission's generated enrollment ordinal. Two
// independently generated handles may return equal key values. They keep
// separate channel budgets. A repeated signing counts at every occurrence.
pub proof fn signing_channels(handles:Seq<nat>,enrollments:nat,caps:Seq<nat>,nissue:nat,global:nat)
    requires enrollments<=caps.len(), handles.len()<=global,
        forall|j:int| 0<=j<handles.len() ==> #[trigger] handles[j]<enrollments,
        forall|i:int| 0<=i<caps.len() ==> count_issues(handles,i as nat)<= #[trigger] caps[i] && caps[i]<=nissue,
    ensures handles.len()<=sum_caps(caps), handles.len()<=global,
        forall|i:int| 0<=i<enrollments ==> #[trigger] count_issues(handles,i as nat)<=nissue,
{
    assert forall|j:int| 0<=j<handles.len() implies #[trigger] handles[j]<caps.len() by {}
    assert forall|i:int| 0<=i<caps.len() implies count_issues(handles,i as nat)<= #[trigger] caps[i] by {}
    all_issued(handles,caps.len());
    sum_handles(handles,caps);
    assert forall|i:int| 0<=i<enrollments implies #[trigger] count_issues(handles,i as nat)<=nissue by {assert(caps[i]<=nissue);}
}
}
