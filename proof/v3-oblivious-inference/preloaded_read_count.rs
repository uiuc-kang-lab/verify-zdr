//! Enrolled 65-byte input. Fees span read_preloaded entry through RET,
//! including File::read, glibc cancellation, syscall and ordinary errno
//! handling. Signal handlers, transparent kernel restarts and a cancellation
//! unwind need their own retirement spans. A returned EINTR is explicit.
use vstd::prelude::*;
verus! {
pub enum Mode { Single, Disabled, Exiting, Cancellable }
pub enum Result { Bytes(nat), Interrupted(bool), Eof, Error(bool), Submitted }
pub struct Attempt {pub mode:Mode,pub result:Result}
pub type Trace=Seq<Attempt>;

// One full positive read, one additional short positive read, one EINTR,
// a lone EOF, a lone terminal errno, and the prefix through the submitted
// syscall instruction. A submitted read has no userspace return yet. A first Rust errno-table install
// is an additional eight instructions on an interrupt or terminal errno.
pub open spec fn fees(mode:Mode)->(nat,nat,nat,nat,nat,nat) {
    match mode {
        Mode::Single=>(117,61,93,169,204,57),
        Mode::Disabled=>(119,63,95,171,206,59),
        Mode::Exiting=>(121,65,97,173,208,61),
        Mode::Cancellable=>(148,92,127,200,235,82),
    }
}
pub const INSTALL:u64=8;
pub open spec fn install(done:bool)->nat {if done {INSTALL as nat} else {0}}
pub open spec fn valid(t:Trace,left:nat,may_install:bool)->bool decreases t.len() {
    t.len()>0 && 0<left<=65 && match t.first().result {
        Result::Bytes(n)=>0<n<=left && if n==left {t.len()==1}
            else {valid(t.skip(1),(left-n) as nat,may_install)},
        Result::Interrupted(set)=>(!set || may_install) && valid(t.skip(1),left,false),
        Result::Eof|Result::Submitted=>t.len()==1,
        Result::Error(set)=>t.len()==1 && (!set || may_install),
    }
}
pub open spec fn acquired(t:Trace)->bool { t.len()>0 && t.last().result is Bytes }
pub open spec fn count(t:Trace)->nat decreases t.len() {
    if t.len()==0 {0} else {
        let f=fees(t.first().mode);
        count(t.skip(1))+match t.first().result {
            Result::Bytes(_)=>if t.len()==1 {f.0} else {f.1},
            Result::Interrupted(set)=>f.2+install(set),
            Result::Eof=>f.3,
            Result::Submitted=>f.5,
            Result::Error(set)=>f.4+install(set),
        }
    }
}
pub proof fn positive_chunks(t:Trace,left:nat,m:Mode)
    requires valid(t,left,true),
        forall|i:int| 0<=i<t.len() ==> #[trigger] t[i].mode==m && t[i].result is Bytes,
    ensures acquired(t),count(t)==fees(m).0+(t.len()-1)*fees(m).1,
    decreases t.len(),
{
    let first=t.first();
    assert(t.len()>0);
    assert(t[t.len()-1].mode==m && t[t.len()-1].result is Bytes);
    assert(t.last()==t[t.len()-1]);
    assert(first==t[0]);
    assert(t[0].mode==m && t[0].result is Bytes);
    reveal_with_fuel(count,2);
    if t.len()==1 {
        assert(first==t[0]);
        assert(t.skip(1).len()==0);
        assert(count(t)==fees(m).0);
    } else {
        let tail=t.skip(1);
        assert(first==t[0]);
        assert forall|i:int| 0<=i<tail.len() implies #[trigger] tail[i].mode==m && tail[i].result is Bytes by {
            assert(tail[i]==t[i+1]);
        }
        positive_chunks(tail,(left-first.result->Bytes_0) as nat,m);
        assert(count(t)==count(tail)+fees(m).1);
        assert((t.len()-1)*fees(m).1==(tail.len()-1)*fees(m).1+fees(m).1) by(nonlinear_arith)
            requires t.len()==tail.len()+1;
    }
}
// The ordinary pre-spawn publication in the enrolled guest yields exactly
// this one syscall result. The guest pipe replay discharges the chunk shape.
pub open spec fn prepublished(m:Mode)->Trace {
    seq![Attempt{mode:m,result:Result::Bytes(65)}]
}
pub proof fn prepublished_fee(m:Mode)
    ensures valid(prepublished(m),65,true),acquired(prepublished(m)),
        count(prepublished(m))==fees(m).0,
{
    let t=prepublished(m);
    reveal_with_fuel(count,2);
    assert(t.first()==t[0] && t.last()==t[0]);
    assert(t.skip(1).len()==0);
}
// Freshly exec'd enrolled static client, before any checkpoint thread.
pub proof fn ordinary_genuine_read()
    ensures count(prepublished(Mode::Single)) == 117,
{
    prepublished_fee(Mode::Single);
}
// k positive short transfers followed immediately by a zero-byte return.
pub open spec fn short_then_eof(t:Trace,left:nat)->bool {
    &&& valid(t,left,true)
    &&& t.last().result is Eof
    &&& forall|i:int| 0<=i<t.len() ==> {
        let a=#[trigger] t[i];
        &&& a.mode is Single
        &&& i<t.len()-1 ==> a.result is Bytes
    }
}
pub proof fn short_eof_fee(t:Trace,left:nat)
    requires short_then_eof(t,left),
    ensures count(t)==169+(t.len()-1)*61,t.len()<=left,
    decreases t.len(),
{
    assert(t.len()>0 && t.first()==t[0] && t.last()==t[t.len()-1]);
    reveal_with_fuel(count,2);
    let tail=t.skip(1);
    if t.len()==1 {assert(tail.len()==0);} else {
        let n=t.first().result->Bytes_0;
        assert(0<n<left);
        assert(tail.last()==t.last());
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i])==t[i+1] by {}
        short_eof_fee(tail,(left-n) as nat);
    }
}
pub struct Preparation {pub read:Trace,pub enters_prepare:bool}
pub open spec fn supported(p:Preparation)->bool {
    valid(p.read,65,true) && (p.enters_prepare ==> acquired(p.read))
}
}
