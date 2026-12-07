use vstd::prelude::*;
verus! {

#[derive(PartialEq, Eq)]
enum Selected { Init, Nsm, Other }

struct Member<D> {
    name: Selected,
    first_archive: bool,
    ordinary: bool,         // regular, single-link member of the accepted newc profile
    owner_execute: bool,
    record: D,              // bytes and SHA-256 of this named member
}

spec fn projection<D>(rows: Seq<Member<D>>, name: Selected) -> Seq<Member<D>>
    decreases rows.len()
{
    if rows.len()==0 { Seq::empty() } else {
        let same = projection(rows.drop_last(), name);
        if rows.last().name==name { same.push(rows.last()) } else { same }
    }
}

// Outer None rejects an archive. Inner None is a selected path not yet seen.
// Names and source containers refer to the actual normalized parser output.
spec fn scan<D>(rows: Seq<Member<D>>, name: Selected, want: D) -> Option<Option<D>>
    decreases rows.len()
{
    if rows.len()==0 { Some(None) } else {
        let old = scan(rows.drop_last(), name, want);
        let row = rows.last();
        if row.name != name { old }
        else if old == Some(None) && row.first_archive && row.ordinary
            && (name!=Selected::Init || row.owner_execute) && row.record==want {
            Some(Some(row.record))
        } else { None }
    }
}

proof fn invariant<D>(rows: Seq<Member<D>>, name: Selected, want: D)
    ensures ({
        let state=scan(rows,name,want);
        let entries=projection(rows,name);
        &&& (state==Some(None)) == (entries.len()==0)
        &&& state==Some(Some(want)) ==> entries.len()==1 && entries[0].first_archive
            && entries[0].ordinary && entries[0].record==want
            && (name==Selected::Init ==> entries[0].owner_execute)
        &&& state.is_some() && state!=Some(None) ==> state==Some(Some(want))
    }),
    decreases rows.len()
{
    if rows.len()>0 {
        invariant(rows.drop_last(),name,want);
        if rows.last().name==name {
            let pre = projection(rows.drop_last(),name);
            if pre.len()==0 { assert(pre.push(rows.last())[0]==rows.last()); }
        }
    }
}

proof fn bootstrap_members<D>(rows: Seq<Member<D>>, init: D, nsm: D)
    requires scan(rows,Selected::Init,init)==Some(Some(init)),
             scan(rows,Selected::Nsm,nsm)==Some(Some(nsm)),
    ensures ({
        let a=projection(rows,Selected::Init);
        let b=projection(rows,Selected::Nsm);
        &&& a.len()==1 && a[0].record==init && a[0].ordinary && a[0].first_archive && a[0].owner_execute
        &&& b.len()==1 && b[0].record==nsm && b[0].ordinary && b[0].first_archive
    })
{
    invariant(rows,Selected::Init,init);
    invariant(rows,Selected::Nsm,nsm);
}
}
