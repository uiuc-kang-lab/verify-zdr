//! Exact source-decoder outcomes for adaptively stopped honest handshake flights.
use crate::read;
use confined_boundary::effects::{self,Error,Io};
#[cfg(verus_keep_ghost)]
use confined_boundary::offer;
use vstd::prelude::*;

verus! {
pub open spec fn prefix(rule:read::Rule,flight:Seq<u8>,budget:nat)->Seq<u8> {
    let frame=effects::frame(flight);
    frame.take(read::cut(rule,frame,budget) as int)
}

pub proof fn correspondence(rule:read::Rule,flight:Seq<u8>,budget:nat,result:Result<usize,Error>,buffer:Seq<u8>)
    requires flight.len()==48,budget<=52,buffer.len()==48,
    ensures ({
        let f=effects::frame(flight);let k=read::cut(rule,f,budget);
        let w=prefix(rule,flight,budget);let n=if k<4{0int}else{k-4};
        &&& w.len()==k<=budget && w.skip(if k<4{k as int}else{4int})==flight.take(n)
        &&& effects::frame_read(result,w,buffer,48) == (
            result==(if k==52 {Ok(48usize)}else{Err(Error::Io)})
            && buffer.take(n)==flight.take(n))
    }),
{
    let f=effects::frame(flight);
    let k=read::cut(rule,f,budget);
    read::bounded(rule,f,budget);
    let w=f.take(k as int);
    assert(offer::word_bytes(48) =~= seq![0u8,0,0,48]) by(compute);
    let n=if k<4{0int}else{k-4};
    let header=if k<4{k as int}else{4int};
    assert(w.skip(header) =~= flight.take(n));
    if k>=4 {assert(offer::word(w,0)==48);}
    match result {
        Ok(m)=>{
            if effects::frame_read(result,w,buffer,48) {
                assert(0<m<=48);
                assert(w.len()==4+m);
                assert(w[3]==offer::word_bytes(m as u32)[3]);
                assert(offer::word_bytes(m as u32)[3] as int==m);
                assert(m==48);
                assert(w.skip(4) =~= buffer.take(48));
            }
            if k==52 && buffer.take(n)==flight.take(n) && m==48 {
                assert(w =~= effects::frame(buffer.take(48)));
            }
        },
        Err(Error::Io)=>{
            if k>=4 {assert(w.skip(4) =~= flight.take(n));}
            if k<4 {assert(buffer.take(0) =~= flight.take(0));}
        },
        _=>{},
    }
}

/// The only transport premise is the actual extension of the socket's read history.
pub fn receive<I:Io>(io:&mut I,buf:&mut[u8;48],Ghost(rule):Ghost<read::Rule>,
    Ghost(packet):Ghost<Seq<u8>>,Ghost(budget):Ghost<nat>)->(result:Result<usize,Error>)
    requires packet.len()==48,budget<=52,
    ensures final(io).observed()==old(io).observed(),
        final(io).received()==old(io).received()+prefix(rule,packet,budget) ==> {
            let k=read::cut(rule,effects::frame(packet),budget);let n=if k<4{0int}else{k-4};
            &&& result==(if k==52{Ok(48usize)}else{Err(Error::Io)})
            &&& final(buf)@.take(n)==packet.take(n)
        },
{
    let result=effects::read_frame(io,buf,48);
    proof {
        let delta=choose|w:Seq<u8>| io.received()==old(io).received()+w && #[trigger] effects::frame_read(result,w,buf@,48);
        if io.received()==old(io).received()+prefix(rule,packet,budget) {
            assert(delta =~= io.received().skip(old(io).received().len() as int));
            assert(prefix(rule,packet,budget) =~= io.received().skip(old(io).received().len() as int));
            correspondence(rule,packet,budget,result,buf@);
        }
    }
    result
}
}
