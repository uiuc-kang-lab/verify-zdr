//! Connect terminal and pending framed reads to effects::read_frame.
use crate::application_read::{Reader,Phase};
use crate::effects::{self,Calls,Call,Error};
use vstd::prelude::*;

verus! {
pub open spec fn calls(r:&Reader)->Calls {
    r.calls().map(|_:int,t:(nat,Seq<u8>,bool)| Call::Read(t.0,t.1,t.2))
}
pub open spec fn result(r:&Reader)->Option<Result<usize,Error>> {
    match r.phase() {
        Phase::IoError=>Some(Err(Error::Io)),Phase::LengthError=>Some(Err(Error::Protocol)),
        Phase::Ready|Phase::Taken=>Some(Ok(r.declared())),_=>None,
    }
}
pub proof fn completed(r:&Reader,capacity:nat)
    requires r.valid(),r.maximum()<=capacity,result(r).is_some(),
    ensures ({
        let w=r.wire();let m=r.maximum() as nat;let end=result(r).unwrap();
        &&& effects::read_outcome(w,capacity,m)==end
        &&& calls(r)==effects::reads(w,capacity,m,end)
        &&& (end matches Ok(n) ==> w==effects::frame(w.skip(4)) && w.skip(4).len()==n && calls(r)==effects::complete_read(w.skip(4)))
        &&& (end matches Err(e) ==> effects::failed_read(w,capacity,m,Some(e),calls(r)))
    }),
{
    let w=r.wire();let c=calls(r);let m=r.maximum() as nat;let end=result(r).unwrap();
    assert(c =~= effects::reads(w,capacity,m,end));
    if end.is_ok() {
        assert(w.take(4)+w.skip(4) =~= w);
        assert(c =~= effects::complete_read(w.skip(4)));
    }
}
pub proof fn pending(r:&Reader)
    requires r.valid(),result(r).is_none(),
    ensures match r.phase() {
        Phase::Header=>calls(r).len()==0 && r.wire().len()<=4 && (!r.active() ==> r.wire().len()==0),
        Phase::Body=>calls(r)==seq![Call::Read(4,r.wire().take(4),true)] && r.wire().len()<=4+r.declared()
            && (!r.active() ==> r.wire().len()==4),
        _=>false,
    },
{
    if r.phase()==Phase::Body {assert(calls(r) =~= seq![Call::Read(4,r.wire().take(4),true)]);}
}
/// Every read_frame return at these capacities has a finite, replayable wire prefix.
pub open spec fn admissible(w:Seq<u8>,m:nat)->bool{
    if w.len()<4 {true} else {
        let n=crate::offer::word(w,0);
        if n==0 || n>m {w.len()==4} else {w.len()<=4+n}
    }
}
pub proof fn from_source(w:Seq<u8>,buffer:Seq<u8>,maximum:usize,end:Result<usize,Error>)
    requires maximum<=buffer.len(),effects::frame_read(end,w,buffer,maximum),
        effects::read_outcome(w,buffer.len(),maximum as nat)==end,
    ensures admissible(w,maximum as nat),
{
    if let Ok(n)=end {
        assert(w==effects::frame(buffer.take(n as int)));
    }
}
pub fn replay(wire:&[u8],maximum:usize)->(r:Reader)
    requires maximum<=61466,admissible(wire@,maximum as nat),
    ensures r.valid(),r.wire()==wire@,r.maximum()==maximum,
        result(&r)==Some(effects::read_outcome(wire@,maximum as nat,maximum as nat)),
        calls(&r)==effects::reads(wire@,maximum as nat,maximum as nat,result(&r).unwrap()),
{
    let mut reader=Reader::new(maximum);
    let header=wire.len().min(4);
    let enter=reader.enter();assert(enter);
    if header>0 {
        let moved=reader.progress(&wire[..header]);assert(moved);
    }
    let success=header==4;
    let done=reader.returned(success);assert(done);
    if success {
        let n=crate::offer::read_word(wire,0) as usize;
        assert(reader.wire() =~= wire@.take(4));
        assert(crate::offer::word(reader.wire(),0)==n);
        if n>0 && n<=maximum {
            assert(reader.phase()==Phase::Body && reader.declared()==n);
            let enter=reader.enter();assert(enter);
            if wire.len()>4 {
                let moved=reader.progress(&wire[4..]);assert(moved);
            }
            let success=wire.len()-4==n;
            let done=reader.returned(success);assert(done);
        }
    }
    assert(reader.wire() =~= wire@);
    proof {completed(&reader,maximum as nat);}
    reader
}

pub proof fn server_receipt<S:crate::server::Primitives>(r:&Reader,ct:Seq<u8>)
    requires r.valid(),r.maximum()==32,result(r).is_some(),
    ensures effects::receipt_result::<S>(ct,r.wire())==match result(r).unwrap(){
        Err(e)=>Err(e),Ok(_)=>if r.wire().skip(4)==S::digest(ct)@ {Ok(())}else{Err(Error::Protocol)},
    },
{
    completed(r,32);
    if result(r).unwrap().is_ok(){
        let w=r.wire();let d=S::digest(ct)@;
        if w==effects::frame(d){assert(w.skip(4) =~= d);}
    }
}

}
