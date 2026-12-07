pub mod reader_diagnostic {
use super::*;
use stopped_public_observer::{Item,Transfer};
use literal_observation::{self as ob,Full};
use schedule_loss::{Cause,unit};
verus! {
pub open spec fn actual(x:Option<&Item<Transfer>>)->Option<Item<Full>> {
    match x{Some(it)=>Some(Item{token:ob::view(&it.token),terminal:it.terminal}),None=>None}
}
pub open spec fn predicted(x:Option<&Transfer>)->Option<Full> {match x{Some(a)=>Some(ob::view(a)),None=>None}}
fn same(a:&Transfer,b:&Transfer)->(yes:bool) ensures yes==(ob::view(a)==ob::view(b)) {
    if a.kind!=b.kind || a.phase!=b.phase || a.source!=b.source ||
       a.destination!=b.destination || a.bytes.len()!=b.bytes.len() {return false;}
    for i in 0..a.bytes.len()
        invariant a.bytes.len()==b.bytes.len(), forall|j:int|0<=j<i ==> a.bytes@[j]==b.bytes@[j] {
        if a.bytes[i]!=b.bytes[i] {return false;}
    }
    assert(a.bytes@ =~= b.bytes@); true
}
// Diagnostic only. A classifier output is not provided as input to the simulator.
pub fn compare(done:bool, x:Option<&Item<Transfer>>, model:Option<&Item<u32>>, value:Option<&Transfer>)->(out:Option<Cause>)
    ensures out==unit(done,actual(x),match model{Some(m)=>Some(*m),None=>None},predicted(value)),
{
    if done {return None;}
    let a=match x {Some(it)=>it,None=>return if model.is_some(){Some(Cause::ExtraReturn)}else{None}};
    let m=match model {Some(it)=>it,None=>return Some(Cause::MissingReturn)};
    match native_receipt::encode(&a.token) {
        Some(code) if code==m.token && a.terminal==m.terminal=>{},
        _=>return Some(Cause::Label)
    }
    if let Some(v)=value {
        if same(&a.token,v) {return None;}
    }
    Some(Cause::Payload)
}
}
}
