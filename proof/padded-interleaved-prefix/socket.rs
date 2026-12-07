//! The actual labelled B transfer on its retained route and its public gate.
use vstd::prelude::*;
use confined_boundary::effects::{Call,Io};
use socket_source::socket_route::{Route,stop_trace::{self,Cause}};
use crate::{duplex as d,interleave as a,prefix as p,read,stopped as st,two};
verus! {
pub open spec fn reading(c:Cause)->bool {c is ShortRead || c is Complete || c is DifferentFrame}
pub open spec fn observed<I:Io,J:Io>(r:Route<I,J>,post:Route<I,J>)->Seq<u8> {
    post.sockets().1.received().skip(r.sockets().1.received().len() as int)
}
pub open spec fn actual(h:st::History,got:Seq<u8>)->a::Prefix {
    a::Prefix{handshake:h,application:Some(Some(got))}
}
pub proof fn match_read<I:Io,J:Io>(r:Route<I,J>,post:Route<I,J>,x:a::Prefix,h:st::History,
    response:d::Frame,z:p::Policy)
    requires stop_trace::trace(r,post),reading(stop_trace::cause(r,post)),r.wire().len()==16425,
    ensures ({
        let bytes=observed(r,post);let w=r.wire();let g=(z.reader)(x,h);
        let mid=two::View{history:h,traffic:Some((Some(w),response))};
        &&& post.sockets().1.log()==r.sockets().1.log().push(Call::Read(16425,bytes,bytes.len()==16425))
        &&& bytes.len()==read::cut(g.rule,w,p::limit(g,w)) && (bytes.len()<16425 ==> bytes==w.take(bytes.len() as int))
            && !(stop_trace::cause(r,post) is DifferentFrame) ==> actual(h,bytes)==p::seen(z,x,mid)
    }),
{
    let bytes=observed(r,post);let w=r.wire();let g=(z.reader)(x,h);
    match stop_trace::cause(r,post){Cause::ShortRead=>{},Cause::DifferentFrame=>{},Cause::Complete=>{
        assert(w.take(w.len() as int) =~= w);
    },_=>{}}
}
pub fn transfer<I:Io,J:Io>(r:&mut Route<I,J>,buffer:&mut[u8],Ghost(x):Ghost<a::Prefix>,
    Ghost(h):Ghost<st::History>,Ghost(z):Ghost<p::Policy>,Ghost(short):Ghost<bool>)->(ok:bool)
    requires old(r).wire().len()==16425, x.application matches Some(Some(first)) && first.len()==16425,
        (z.reader)(x,h)==p::fixed(if short {11nat}else{16425nat}),
    ensures final(r).owner()==old(r).owner(),stop_trace::trace(*old(r),*final(r)),
        ({
            let c=stop_trace::cause(*old(r),*final(r));let w=old(r).wire();let b=observed(*old(r),*final(r));
            let mid=two::View{history:h,traffic:Some((Some(w),None))};
            let y=p::seen(z,x,mid);let got=actual(h,b);
            &&& ok==(c is Complete)
            &&& reading(c) ==> final(r).sockets().1.log()==old(r).sockets().1.log().push(Call::Read(16425,b,b.len()==16425))
            &&& ((short && c is ShortRead && b.len()==11) || (!short && c is Complete)) ==> {
                &&& p::native_gate(x,got)==p::native_gate(x,y) && p::native_gate(x,y)==!short
                &&& ok==!short
                &&& (!short || b==w.take(11)) ==> got==y
            }
        }),
{
    let ok=r.transfer(buffer);
    proof {
        let c=stop_trace::cause(*old(r),*r);let w=old(r).wire();
        if reading(c) {
            match_read(*old(r),*r,x,h,None,z);
            p::native_read(x,h,w,None,z,short,|_:d::Frame|None);
            if c is Complete {assert(w.take(w.len() as int) =~= w);}
        }
    }
    ok
}
}
