//! Project a locally resolved framed end onto its already delivered public ciphertext buffer.
use vstd::prelude::*;
use crate::{activation::Buffer,driver::{self,Local,Socket},reader,routing as r};
use confined_boundary::offer;
verus! {
pub fn observe(sockets:&[Socket],owner:usize,budget:usize,frame:&mut Buffer)->(completed:bool)
    requires old(frame).valid(),!old(frame).ended(),owner==old(frame).owner(),owner<sockets.len(),
        old(frame).phase()==sockets[owner as int].phase,
        sockets[owner as int].offset==old(frame).offset(),
        reader::framed(Some(old(frame).wire())),
        ({
            let s=sockets[owner as int];let prefix=if s.phase==3 {s.request}else{s.response};
            prefix matches Some(p) ==> p@==old(frame).wire().take(s.offset as int)
        }),
    ensures completed==(reader::known(driver::memory(sockets),r::Read{address:owner as nat,budget:budget as nat})
                           ==Some(r::Answer::Bytes(seq![],true))),
        !completed ==> *final(frame)==*old(frame),
        completed ==> final(frame).ended() && final(frame).offset()==old(frame).offset()
            && final(frame).wire()==old(frame).wire() && final(frame).valid()
            && final(frame).owner()==owner && final(frame).phase()==old(frame).phase(),
{
    match driver::answer(sockets,owner,budget) {
        Local::End=>{
            let s=&sockets[owner];let phase=s.phase as u8;
            proof {
                let m=driver::memory(sockets);let q=r::Read{address:owner as nat,budget:budget as nat};
                assert(reader::known(m,q)==Some(r::Answer::Bytes(seq![],true)));
                assert(m.cursors[owner as int].phase==s.phase);
                assert(m.seen[owner as int]==(driver::bytes(s.request),driver::bytes(s.response)));
                let p=(if s.phase==3{s.request}else{s.response}).unwrap();
                let wire=frame.wire();
                assert(s.phase==3 || s.phase==4);assert(p@.len()>=4);
                assert(p@.take(4) =~= wire.take(4));
                assert(offer::word(p@,0)==offer::word(wire,0));
                assert(frame.offset()==wire.len());
            }
            let poll=frame.read(owner,phase,budget);
            proof {assert(poll.unwrap().0@ =~= Seq::<u8>::empty());}
            true
        },
        _=>false,
    }
}
}
