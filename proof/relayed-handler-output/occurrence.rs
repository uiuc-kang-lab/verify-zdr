use vstd::prelude::*;
use crate::multiplexed_session_relay as relay;

verus! {

pub struct Window {pub id:usize,pub start:int,pub end:int}

pub open spec fn eligible(t:Seq<relay::Byte>,w:Window)->bool {
    0<=w.start<=w.end<=t.len() && relay::drained(t.take(w.start),w.id)
}

pub open spec fn offset(t:Seq<relay::Byte>,w:Window)->int {
    relay::reads(t.take(w.end),w.id,false).len() as int-1
}

proof fn at(t:Seq<relay::Byte>,i:int)
    requires relay::legal(t),0<=i<t.len(),
    ensures relay::step(t.take(i),t[i]),
{
    relay::prefix_history(t,i+1,t[i].id,t[i].to_service,t[i].write);
    assert(t.take(i+1).drop_last() =~= t.take(i));
}

proof fn last_read(t:Seq<relay::Byte>,id:usize,start:int,end:int)
    requires relay::legal(t),0<=start<=end<=t.len(),
        relay::reads(t.take(start),id,false).len()<relay::reads(t.take(end),id,false).len(),
    ensures exists|i:int| start<=i<end && relay::matches(#[trigger] t[i],id,false,false)
        && t[i].offset as int+1==relay::reads(t.take(end),id,false).len()
        && t[i].value==relay::reads(t.take(end),id,false).last(),
    decreases end-start,
{
    let i=end-1; let before=t.take(i); let after=t.take(end);
    assert(after.drop_last() =~= before);
    assert(after.last()==t[i]);
    if relay::matches(t[i],id,false,false) {
        at(t,i);
        assert(relay::reads(after,id,false)==relay::reads(before,id,false).push(t[i].value));
    } else {
        assert(relay::reads(after,id,false)==relay::reads(before,id,false));
        last_read(t,id,start,i);
    }
}

pub open spec fn terminal(t:Seq<relay::Byte>,w:Window,read:int,write:int)->bool {
    &&& w.start<=write<read<w.end && relay::matches(t[read],w.id,false,false)
    &&& t[read].offset==offset(t,w) && relay::origin(t,read,write)
    &&& t[read].value==relay::reads(t.take(w.end),w.id,false).last()
    &&& forall|j:int| #[trigger] relay::origin(t,read,j) ==> j==write
}

pub proof fn terminal_write(t:Seq<relay::Byte>,w:Window)
    requires relay::legal(t),eligible(t,w),
        relay::reads(t.take(w.start),w.id,false).len()<=offset(t,w),
    ensures exists|i:int,j:int| #[trigger] terminal(t,w,i,j),
{
    last_read(t,w.id,w.start,w.end);
    let i=choose|i:int| w.start<=i<w.end && relay::matches(#[trigger] t[i],w.id,false,false) && t[i].offset==offset(t,w)
        && t[i].value==relay::reads(t.take(w.end),w.id,false).last();
    relay::read_origin(t,i);
    let j=choose|j:int| relay::origin(t,i,j) && forall|k:int| #[trigger] relay::origin(t,i,k) ==> k==j;
    if j<w.start {
        at(t,j);
        let before=t.take(w.start);
        relay::prefix_history(before,j+1,w.id,false,true);
        assert(before.take(j+1) =~= t.take(j+1));
        assert(t.take(j+1).drop_last() =~= t.take(j));
        assert(t.take(j+1).last()==t[j]);
        assert(relay::writes(t.take(j+1),w.id,false)==relay::writes(t.take(j),w.id,false).push(t[j].value));
    }
    assert(terminal(t,w,i,j));
}

/// Even when ciphertexts repeat, two nonempty, ordered calls on the same
/// socket consume different final response bytes. Across sockets the ID differs.
pub proof fn distinct(t:Seq<relay::Byte>,x:Window,y:Window)
    requires eligible(t,x),eligible(t,y),x.id!=y.id || x.end<=y.start,
        relay::reads(t.take(y.start),y.id,false).len()<=offset(t,y),
    ensures x.id!=y.id || offset(t,x)<offset(t,y),
{
    if x.id==y.id {
        relay::prefix_history(t.take(y.start),x.end,x.id,false,false);
        assert(t.take(y.start).take(x.end) =~= t.take(x.end));
    }
}

}
