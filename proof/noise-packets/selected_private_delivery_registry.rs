// Specifications over the addressed registry before the actual delivery modifies its row.
verus! {
pub open spec fn selected_seat<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant)->bool where G::Reply:SecondReply,
{
    let k=g.seat() as int;
    &&& 0<=k<r.rows().len() && r.rows()[k].binding()==g && r.rows()[k].live().is_some()
}
pub open spec fn deliverable<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant)->bool where G::Reply:SecondReply,
{
    let k=g.seat();
    &&& selected_seat(r,g) && r.rows()[k as int].live().unwrap().phase()==Phase::Submitted
    &&& r.ledger().base().matches(g) && r.ledger().base().view().at(k).released()
}
pub open spec fn delivery_failure<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant)->bool where G::Reply:SecondReply,
{
    let k=g.seat() as int;let store=r.ledger().base().view();
    &&& deliverable(r,g) && r.rows()[k].live().unwrap().grant()==g
    &&& unmatched_origin::<X>(r.rows()[k].live().unwrap(),store.machine().applications(),store.entries()[k].live())
}
pub open spec fn faithful_owner<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant)->bool where G::Reply:SecondReply,
{
    let k=g.seat() as int;let store=r.ledger().base().view();let j=store.entries()[k].live();
    &&& deliverable(r,g) && r.rows()[k].live().unwrap().chronological(store.machine().applications(),j)
    &&& faithful_delivery::<X>(j)
}
pub open spec fn relayed_owner<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant)->bool where G::Reply:SecondReply,
{
    faithful_owner(r,g) && identical_wires(r.ledger().base().view().entries()[g.seat() as int].live())
}
pub open spec fn released_record<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant,p:PrivateResponse)->bool where G::Reply:SecondReply,
{
    let k=g.seat();let row=r.rows()[k as int];let at=r.ledger().base().view().at(k);
    &&& deliverable(r,g) && row.binding()==g && row.live().unwrap().grant()==g && row.phase()==Phase::Submitted
    &&& row.submitted()==Some(row.live().unwrap().body()) && at.pending()==Some(p)
    &&& records::response_valid(p.record@,g.request_id(),at.limit()) && p.status==p.record@[9]
}
pub open spec fn unique_owners<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant,request_index:usize,response_index:usize)->bool where G::Reply:SecondReply,
{
    let store=r.ledger().base().view();let log=store.machine().applications();let j=store.entries()[g.seat() as int].live();
    &&& faithful_owner(r,g)
    &&& j.qopen.unwrap().pos==request_index && j.ropen.unwrap().pos==response_index
    &&& public_origin::at_receive(log,request_index as int)==Some(public_origin::Origin::Unique(j.qsend.unwrap().pos as usize))
    &&& public_origin::at_receive(log,response_index as int)==Some(public_origin::Origin::Unique(j.rsend.unwrap().pos as usize))
}
pub proof fn unique_relays<'b,G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,H,X,A>,g:Grant,qi:usize,ri:usize) where G::Reply:SecondReply,
    requires r.valid(),confined_boundary::source_transport_handoff::primitive_laws::<X>(),unique_owners(r,g,qi,ri),
    ensures relayed_owner(r,g),
{
    let k=g.seat();let store=r.ledger().base().view();let j=store.entries()[k as int].live();
    let a=r.rows()[k as int].live().unwrap();r.owner_history(k);
    assert(a.grant()==g);
    assert(j.qsend.is_some() && j.qopen.is_some() && j.rsend.is_some() && j.ropen.is_some());
    assert(store.entries()[k as int].addr()==g.address());
    store.classify_enrolled_open(k,true,qi);
    store.classify_enrolled_open(k,false,ri);
}
}
