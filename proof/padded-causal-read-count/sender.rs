//! Executable response to a reached public return notice on a selected public frame.
use vstd::prelude::*;
use confined_boundary::stream::Step;
use crate::{demand::{ReadNotice,RawRow},disclosure,raw_driver as driver,raw_history as h,wire_port::Read};
verus! {
pub open spec fn visible(k:Read,cut:usize,ask:usize,frame:Seq<u8>,notice:ReadNotice)->Option<driver::Visible>{
    match disclosure::decode(k,cut,ask,notice){
        None=>None,Some(g)=>match driver::raw(k,frame,cut,ask,g){
            Ok(p)=>Some(driver::event(h::Event::Physical(p))),Err(_)=>None}
    }
}
// The frame is supplied by the caller's public packet bank for this ticket.
pub fn respond(k:Read,cut:usize,ask:usize,frame:&[u8],notice:ReadNotice)->(out:Option<h::Physical>)
    ensures (match out{Some(p)=>Some(driver::event(h::Event::Physical(p))),None=>None})==visible(k,cut,ask,frame@,notice),
{
    let (j,at,n,step)=match notice {ReadNotice::Issue(_,_,_)=>return None,ReadNotice::Return(j,at,n,s)=>(j,at,n,s)};
    if j.socket!=k.socket || j.phase!=k.phase || j.offset!=k.offset || j.budget!=k.budget ||
       at!=cut || n!=ask || ask==0{return None;}
    let r=match step {
        Step::Interrupted=>RawRow::Interrupted,Step::Failed=>RawRow::Failed,
        Step::Progress(0)=>RawRow::Eof,
        Step::Progress(count)=>{
            if count>ask || cut>frame.len() || count>frame.len()-cut{return None;}
            let b=driver::copy(frame,cut,count);
            proof {driver::payload(k,frame@,cut,ask,count);}
            RawRow::Bytes(b)
        },
    };
    Some(h::Physical{ticket:k,cut,demand:ask,returned:r})
}
}
