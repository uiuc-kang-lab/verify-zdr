pub mod selected {
use super::*;
#[cfg(verus_keep_ghost)]
use super::uniform::{all,safe,fits};
use source_dummy::{Role,SourceCommand,WireCommand};
use vstd::prelude::*;
verus! {
// Implement the *public* concrete interpretation of the two generated CV ifs.
// The guarded reduction forwards the original tuple. Only its challenger selects the arm.
pub open spec fn arm(role:Role,raw:Seq<u8>,known:bool,bit:bool)->Seq<u8> {
    let alternate=if known {raw} else {source_dummy::dummy(role,source_dummy::packet::zero(raw).len())};
    if bit {raw} else {alternate}
}
pub proof fn actual(role:Role,raw:Seq<u8>,known:bool,bit:bool,counter:u64)
    ensures ({
        let plain=arm(role,raw,known,bit);
        let cmd=if known {SourceCommand::Known(role,raw)} else {SourceCommand::Private(role,raw)};
        &&& source_dummy::cv(cmd,bit)==WireCommand::Send(role,plain)
        &&& plain.len()==raw.len()
        &&& source_dummy::packet::zero(plain)==source_dummy::packet::zero(raw)
        &&& (counter==0 && source_dummy::packet::zero(raw)==source_dummy::packet::zero(arm(role,raw,known,false)))==(counter==0)
    }) { source_dummy::prepare_guard(role,raw,known,counter);source_dummy::length_equation(role,raw); }
pub proof fn from_public_row(rows:Seq<Wire>,i:int,bit:bool)
    requires all(rows),0<=i<rows.len(),
    ensures ({
        let w=rows[i];let request=w.call.channel==Input::InitiatorSend;
        if request || w.call.channel==Input::ResponderSend {
            match w.body {
                Value::Send(raw,known,n)=>{
                    let r=if request{Role::Request}else{Role::Response};
                    let m=arm(r,raw,known,bit);
                    &&& m.len()==raw.len() && fits(w.call.channel,m.len())
                    &&& source_dummy::packet::zero(m)==source_dummy::packet::zero(raw)
                    &&& 16+m.len()<=if request{16417nat}else{61466nat}
                },
                _=>false,
            }
        } else {admissible(w)}
    }) {
    let w=rows[i];assert(safe(w));
    if let Value::Send(raw,known,n)=w.body {
        actual(if w.call.channel==Input::InitiatorSend{Role::Request}else{Role::Response},raw,known,bit,n);
    }
}
}
}
