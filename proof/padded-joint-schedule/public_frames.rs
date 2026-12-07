//! The receipt scheduler's saved bytes are exactly the prefixes supplied by addressed reads.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{addressed::Address,duplex::Frame,joint_view as j,queue_game,routing as r,schedule as s,two,workers::Views};
verus! {
pub open spec fn exposed(v:two::View,c:r::Cursor,phase:nat)->Frame {
    if c.phase<phase || (c.phase==phase && c.offset==0) {None}
    else {match r::slot(v,phase) {
        r::Slot::Present(b)=>Some(if c.phase>phase {b}else{b.take(c.offset as int)}),
        _=>None,
    }}
}
pub open spec fn pair(v:two::View,c:r::Cursor)->s::Frames {(exposed(v,c,3),exposed(v,c,4))}
pub open spec fn faithful(v:Views,st:s::State)->bool {
    st.c.len()<=v.len() && st.c.len()==st.seen.len() && r::valid(v.take(st.c.len() as int),st.c) &&
    forall|i:int|0<=i<st.c.len() ==> #[trigger] st.seen[i]==pair(v[i],st.c[i])
}
pub proof fn empty(v:Views,q:queue_game::State<()>) ensures faithful(v,s::initial(q)) {
    assert(v.take(0) =~= seq![]);
}
proof fn append(v:two::View,c:r::Cursor,b:Seq<u8>,short:bool,frame:Seq<u8>,phase:nat,new:r::Cursor)
    requires c.phase==phase,r::slot(v,phase)==r::Slot::Present(frame),c.offset<=frame.len(),
        b==frame.subrange(c.offset as int,(c.offset+b.len()) as int),c.offset+b.len()<=frame.len(),
        if short {c.offset+b.len()==frame.len() && new==r::Cursor{phase:phase+1,offset:0}}
        else {b.len()>0 && new==r::Cursor{phase,offset:c.offset+b.len()}},
    ensures Some(j::bytes(exposed(v,c,phase))+b)==exposed(v,new,phase),
{
    if c.offset==0 {assert(frame.take(0) =~= seq![]);}
    assert(j::bytes(exposed(v,c,phase))==frame.take(c.offset as int));
    let end=(c.offset+b.len()) as int;
    assert(frame.take(end) =~= frame.take(c.offset as int)+b);
    if short {assert(frame.take(end) =~= frame);}
}
pub proof fn read(v:Views,st:s::State,q:r::Read)
    requires faithful(v,st),
    ensures ({
        let view=v.take(st.c.len() as int);let a=r::answer(view,st.c,q);
        let pos=if q.address<st.c.len(){st.c[q.address as int]}else{r::origin()};
        let c=r::next(st.c,q,a);let seen=s::record(st.seen,pos,q,a);
        faithful(v,s::State{c,seen,..st})
    }),
{
    let n=st.c.len();let view=v.take(n as int);let a=r::answer(view,st.c,q);
    let i=q.address as int;let pos=if i<n{st.c[i]}else{r::origin()};
    let c=r::next(st.c,q,a);let seen=s::record(st.seen,pos,q,a);
    r::progress(view,st.c,q);
    if i<n && q.budget>0 && pos.phase<5 {
        assert(view[i]==v[i]);
        if let r::Slot::Present(f)=r::slot(v[i],pos.phase) {
            r::resumed(view,st.c,q,f);
            if let r::Answer::Bytes(b,short)=a {
                append(v[i],pos,b,short,f,pos.phase,c[i]);
            }
        }
    }
    assert forall|k:int|0<=k<c.len() implies #[trigger] seen[k]==pair(v[k],c[k]) by {
        assert(st.seen[k]==pair(v[k],st.c[k]));
        if k!=i {assert(c[k]==st.c[k]);}
    }
}
pub proof fn preserved<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,signal:Seq<u8>,a:s::Action)
    requires faithful(v,st),
    ensures faithful(v,s::advance::<D>(v,idx,st,signal,a)),
{
    match a {
        s::Action::Read(q)=>read(v,st,q),
        s::Action::NextLaunch=>if st.c.len()<v.len(){
            let after=s::advance::<D>(v,idx,st,signal,a);
            let old=crate::online::State{cursors:st.c,log:seq![]};
            crate::online::launch_step(v,old);
            assert forall|i:int|0<=i<after.c.len() implies #[trigger] after.seen[i]==pair(v[i],after.c[i]) by {
                if i<st.c.len(){assert(st.seen[i]==pair(v[i],st.c[i]));}
            }
        },
        _=>{},
    }
}
pub proof fn run<D:Hash>(v:Views,idx:Seq<Address>,st:s::State,z:s::Schedule,n:nat)
    requires faithful(v,st),
    ensures faithful(v,s::walk::<D>(v,idx,st,z,n).state),decreases n,
{
    if n>0 {if let Some((signal,a))=s::decision(st,z){
        if !(a is NextLaunch) || st.c.len()<v.len() {
            preserved::<D>(v,idx,st,signal,a);run::<D>(v,idx,s::advance::<D>(v,idx,st,signal,a),z,(n-1) as nat);
        }
    }}
}
pub proof fn receipt_frames(v:Views,idx:Seq<Address>,st:s::State,a:Address)
    requires faithful(v,st),s::eligible(st,idx,a),
    ensures st.seen[a.socket as int]==match v[a.socket as int].traffic {Some(frames)=>frames,None=>(None,None)},
{
    let i=a.socket as int;assert(st.seen[i]==pair(v[i],st.c[i]));
}
}
