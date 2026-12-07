//! Request-transfer evidence attached to every completed invocation of Pool::run.
use super::{Route,stop_trace::{self as tr,Cause},completion::{Run,Stage}};
use crate::addressed::Address;
use confined_boundary::effects::{Call,Io};
use vstd::prelude::*;
verus! {
pub open spec fn read_bytes<I:Io,J:Io>(before:Route<I,J>,after:Route<I,J>)->Seq<u8> {
    after.sockets().1.received().skip(before.sockets().1.received().len() as int)
}
pub open spec fn attached<I:Io,J:Io>(before:Route<I,J>,v:Run<I,J>)->bool {
    let snap=v.request_snapshot();
    &&& tr::trace(before,snap)
    &&& snap.owner()==before.owner() && snap.spent() && snap.wire()==before.wire()
    &&& (!(tr::cause(before,snap) is Complete) ==> v.at()==Stage::RequestStopped &&
        v.stopped_route()==snap && v.private().is_none())
}
/// A's fixture gate compares lengths; the byte-preservation premise comes from the peer stream.
pub proof fn peer_read<I:Io,J:Io>(addr:Address,b:Route<I,J>,out:Run<I,J>,a_prefix:Seq<u8>)
    requires attached(b,out),b.owner()==addr,b.wire().len()==16425,a_prefix.len()==16425,
        read_bytes(b,out.request_snapshot()).len()==11 || read_bytes(b,out.request_snapshot()).len()==16425,
        read_bytes(b,out.request_snapshot()).is_prefix_of(b.wire()),
    ensures ({
        let s=out.request_snapshot(); let seen=read_bytes(b,s); let permit=seen.len()==a_prefix.len();
        let (c,j)=b.sockets();let(d,k)=s.sockets();
        &&& s.owner()==addr && s.spent() && s.wire()==b.wire()
        &&& d.observed()==c.observed()+b.wire() && d.received()==c.received()
        &&& d.log()==c.log().push(Call::Write(b.wire(),b.wire(),true)).push(Call::Flush(true))
        &&& k.observed()==j.observed() && k.received()==j.received()+b.wire().take(seen.len() as int)
        &&& k.log()==j.log().push(Call::Read(16425,seen,permit))
        &&& if permit {
            tr::cause(b,s) is Complete && seen==b.wire()
        } else {
            tr::cause(b,s) is ShortRead && seen==b.wire().take(11) && out.at()==Stage::RequestStopped &&
            out.private().is_none() && out.stopped_route()==s
        }
    }),
{
    let s=out.request_snapshot();let seen=read_bytes(b,s);
    assert(seen =~= b.wire().take(seen.len() as int));
    if seen.len()==16425 { assert(seen =~= b.wire()); }
    match tr::cause(b,s) {
        Cause::BeforeIo|Cause::WriteReturnedFalse|Cause::FlushReturnedFalse=>{
            assert(seen =~= Seq::<u8>::empty());
        },
        _=>{},
    }
}
}
