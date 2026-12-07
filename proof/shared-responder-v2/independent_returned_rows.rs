//! Collect only after the two independent endpoint operations have returned.
use super::{Checkpoint,client,RawPort,ApplicationRoute,TrafficOracle,PublicProjection,Digest,Primitives,Handler,SecondReply,Ledger,Sessions,Host};
use super::{online_receipt_driver as driver,online_receipt_policy::Online,original_recipient::Writers};
use vstd::prelude::*;
use mixed_receipt::{Return,mixed_observer::{Command,Cuts}};
#[cfg(verus_keep_ghost)] use mixed_receipt::mixed_observer::{returned_on,visible};
use application_scheduler::{PrivateResponse,private_ports::Grant};
use owned_application::{PrivatePort,PrivateResult,borrowed_ideal_receipt::retry_private_port::LegacyStep};
use independent_private::rounds::Output;
#[cfg(verus_keep_ghost)] use independent_private::rounds::original_delivery;

verus! {
/// The first component is the endpoint selected for wire work and the second for private delivery.
pub type Selection = (Option<usize>,Option<usize>);
pub open spec fn selected(label:usize,want_wire:bool,want_private:bool)->Selection {
    (if want_wire {Some(label)}else{None}, if want_private{Some(label)}else{None})
}
pub open spec fn completed<H:Checkpoint>(received:Option<PrivateResult<H>>)->Option<Output>{
    match received{
        Some(v)=>Some(Output{address:(v.order().ep().attempt,v.order().ep().context),socket:v.order().socket(),
            home:v.order().home(),bytes:v.response().produced().bytes()}),
        None=>None,
    }
}

/// These two return types are exactly those of original_recipient::Writers::step and
/// v2_recipient::step. All inputs to the collector, including the private receipts, are erased.
pub proof fn collect<H:Checkpoint>(history:Cuts,label:usize,cmd:Command,
        old_command:Selection,v2_command:Selection,
        original:(Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>),
        v2:(Option<Return>,bool,Ghost<Option<PrivateResult<H>>>))->(after:Cuts)
    requires history.valid(),
        old_command==selected(label,cmd.wire_old,cmd.private_old),
        v2_command==selected(label,cmd.wire_v2,cmd.private_v2),
        returned_on(cmd.wire_old,label,original.0),returned_on(cmd.wire_v2,label,v2.0),
        original.2@.1.returned==original.1,original_delivery(original.2@.0,cmd.private_old,original.2@.1),
        v2.1==v2.2@.is_some(),v2.2@ matches Some(v) ==> cmd.private_v2 && v.order().socket()==label,
    ensures after.valid(),after.rows()==history.rows().push(after.rows().last()),
        ({let r=after.rows().last();let t=r.delivery();
          &&& r.public_choice()==(v2_command.0,old_command.0) && r.private_choice().0==v2_command.1
          &&& r.private_choice().1==if old_command.1.is_some(){Some(match original.2@.0{Some(g)=>Some(g.address()),None=>None})}else{None}
          &&& r.args()==(cmd,label) && r.original()==original.0 && r.v2()==v2.0
          &&& t.recipient()==original.2@.0 && t.original()==original.2@.1 && t.original().returned==original.1
          &&& t.v2()==completed(v2.2@) && t.v2().is_some()==v2.1
          &&& r.published(true)==visible(v2.0) && r.published(false)==visible(original.0)
          &&& (forall|auth:bool| #[trigger] r.private(true,auth)==super::v2_recipient::replies(v2.2@))
          &&& r.private(false,false)==original.2@.1.observed && r.private(false,true)==original.2@.1.authorized
        }),
{
    let after=history.receive_arms(label,cmd,original.0,v2.0,original.2@.0,original.2@.1,completed(v2.2@));
    let row=after.rows().last();
    match v2.2@{Some(v)=>{assert(row.delivery().v2().unwrap().bytes==v.response().produced().bytes());},None=>{}}
    after
}

/// A comparison harness for a represented round. Each driver's actions and feedback
/// depend only on that world. The collector is erased and runs after both return.
pub fn compare_round<'p,'b,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,
        G:TrafficOracle,J:PublicProjection,D:Digest,X:Primitives,A:Handler,V:Host,O:Host>(
    app:&mut Sessions<'p,C,N,R,H,P>,v2_policy:&mut Online,v2_host:&mut V,v2_wire:bool,v2_private:Option<usize>,
    writers:&mut Writers<'b>,ledger:&mut Ledger<'b,G,J,D,X,A>,old_policy:&mut Online,old_host:&mut O,
    old_wire:bool,old_private:Option<usize>,Ghost(label):Ghost<usize>,Ghost(history):Ghost<Cuts>,
)->(out:((Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>),
        (Option<Return>,bool,Ghost<Option<PrivateResult<H>>>),Ghost<Cuts>))
    where G::Reply:SecondReply,
    requires old(app).valid(),old(ledger).valid(),old(writers).valid(),old(v2_policy).valid(),old(old_policy).valid(),history.valid(),
        (driver::choice(*old(v2_policy),v2_wire),v2_private)==selected(label,v2_wire,v2_private.is_some()),
        (driver::choice(*old(old_policy),old_wire),old_private)==selected(label,old_wire,old_private.is_some()),
    ensures final(app).valid(),final(ledger).valid(),final(writers).valid(),
        driver::recorded(*old(v2_policy),*final(v2_policy),v2_wire,*old(v2_host),*final(v2_host),
            if v2_wire {old(app).receipt_window(label)}else{None},out.1.0),
        driver::recorded(*old(old_policy),*final(old_policy),old_wire,*old(old_host),*final(old_host),
            if old_wire {old(writers).window(old(ledger),label)}else{None},out.0.0),
        out.2@.valid(),out.2@.rows()==history.rows().push(out.2@.rows().last()),
        ({let row=out.2@.rows().last();
            &&& row.args()==(Command{wire_v2:v2_wire,wire_old:old_wire,private_v2:v2_private.is_some(),private_old:old_private.is_some()},label)
            &&& row.public_choice()==(driver::choice(*old(v2_policy),v2_wire),driver::choice(*old(old_policy),old_wire))
            &&& row.private_choice().0==v2_private
            &&& row.private_choice().1==match old_private{Some(s)=>Some(match old(writers).grant(s){Some(g)=>Some(g.address()),None=>None}),None=>None}
            &&& row.original()==out.0.0 && row.v2()==out.1.0
            &&& row.delivery().original().returned==out.0.1 && row.delivery().v2().is_some()==out.1.1
            &&& row.published(false)==visible(out.0.0) && row.published(true)==visible(out.1.0)
            &&& (forall|auth:bool| #[trigger] row.private(true,auth)==super::v2_recipient::replies(out.1.2@))
            &&& row.private(false,false)==out.0.2@.1.observed && row.private(false,true)==out.0.2@.1.authorized
        }),
{
    let original=driver::original(writers,ledger,old_policy,old_host,old_wire,old_private);
    let v2=driver::v2(app,v2_policy,v2_host,v2_wire,v2_private);
    let ghost cmd=Command{wire_v2:v2_wire,wire_old:old_wire,private_v2:v2_private.is_some(),private_old:old_private.is_some()};
    let ghost checked;
    proof{
        assert(returned_on(old_wire,label,original.0)) by {if let Some(r)=original.0 {match r{Return::Write{..}|Return::Flush{..}=>{}}}}
        assert(returned_on(v2_wire,label,v2.0)) by {if let Some(r)=v2.0 {match r{Return::Write{..}|Return::Flush{..}=>{}}}}
        checked=collect::<H>(history,label,cmd,(driver::choice(*old(old_policy),old_wire),old_private),
            (driver::choice(*old(v2_policy),v2_wire),v2_private),original,v2);
    }
    (original,v2,Ghost(checked))
}

}
