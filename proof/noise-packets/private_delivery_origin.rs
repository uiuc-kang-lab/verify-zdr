// A submission remembers the exact port row that actually caused its Submit event.
verus! {
impl Account<'_> {
    pub closed spec fn submit_mark(&self)->Option<(int,(Call,In,Out))> {self.submission@}
    pub open spec fn submitted_to(&self,log:Seq<(Call,In,Out)>,j:LiveOrigins)->bool {
        self.submit_mark() matches Some(t) && j.qsend matches Some(s) && t.0==s.pos
            && 0<=t.0<log.len() && log[t.0]==t.1
    }
    pub open spec fn chronological(&self,log:Seq<(Call,In,Out)>,j:LiveOrigins)->bool {
        let (a,c)=self.grant().address();
        &&& self.submitted_to(log,j) && j.qopen.is_some() && j.rsend.is_some() && j.ropen.is_some()
        &&& addressed_live(a,c,true,j.qsend.unwrap(),j.qopen.unwrap())
        &&& addressed_live(a,c,false,j.rsend.unwrap(),j.ropen.unwrap())
        &&& j.qopen.unwrap().pos<j.rsend.unwrap().pos
    }
}
impl<'brand> Account<'brand> {
    /// The hypothesis names only actual addressed events, both source comparisons and relayed wire bytes.
    pub proof fn exact_source_qualifies<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>(
        &self,l:&Ledger<'brand,G,P,H,X,A>) where G::Reply:SecondReply,
        requires l.valid(),self.disciplined(),self.phase()==Phase::Submitted,l.base().matches(self.grant()),
            confined_boundary::source_transport_handoff::primitive_laws::<X>(),
            {let store=l.base().view();let j=store.entries()[self.grant().seat() as int].live();
             self.chronological(store.machine().applications(),j) && faithful_delivery::<X>(j) && identical_wires(j)},
        ensures l.qualified(self.grant(),self.body()), {
            let g=self.grant();let p=l.base().view().at(g.seat());let w=l.witness(g).unwrap();let j=l.base().view().entries()[g.seat() as int].live();
            &&& w.input()==self.body() && p.pending().unwrap().record@==j.rsend.unwrap().named
            &&& w.source().allowed(self.body(),w.output(),w.completion())
            &&& composition::response_for(seq![1u8]+g.request_id()+self.body(),w.output(),w.completion(),j.rsend.unwrap().named,p.limit())
        },
    {
        let g=self.grant();let k=g.seat();let store=l.base().view();let entry=store.entries()[k as int];let at=store.at(k);
        let j=entry.live();let q=j.qsend.unwrap();let r=j.rsend.unwrap();let qo=j.qopen.unwrap();let ro=j.ropen.unwrap();
        assert(SharedConversations::fits(entry,store.machine()));
        store.live_origin_at(k,true);store.live_origin_at(k,false);
        assert(q.named==qo.record && r.named==ro.record);
        let request=seq![1u8]+g.request_id()+self.body();let t=self.submit_mark().unwrap();
        assert(t.1.1 matches In::Request(bytes,false) && bytes@==request);
        assert(q.logged(store.machine().applications(),true));assert(request==q.submitted && q.named==request);
        assert(g.request_id().len()==8);assert(request.skip(9) =~= self.body());assert(request.subrange(1,9) =~= g.request_id());
        assert(j.current(at.endpoint(),at.pending()));
        assert(at.endpoint().delivery_backed());
        let w=at.endpoint().source_open().unwrap();assert(r.service_input==Some(qo));
        assert(w.record==qo.record && w.selected==r.named && at.pending().unwrap().record@==ro.record);
        let (output,done)=choose|output:Seq<u8>,done:Completion|
            at.endpoint().producer().last_observed()==Some((w.record.skip(9),output,done))
                && composition::selected(done,output,w.selected[9],w.selected.skip(10));
        assert(l.witness(g).is_some());let obs=l.witness(g).unwrap();
        assert(obs.input()==self.body() && obs.output()==output && obs.completion()==done);
        assert(at.valid() && at.endpoint().producer().ready() && obs.valid());
        assert(w.selected.skip(10) =~= w.selected.subrange(10,w.selected.len() as int));
    }
}
pub open spec fn faithful_delivery<X:ResidentPrimitives>(j:LiveOrigins)->bool {
    faithful_live_send::<X>(j.qkey,j.qsend.unwrap()) && faithful_live_send::<X>(j.rkey,j.rsend.unwrap())
}
pub open spec fn identical_wires(j:LiveOrigins)->bool {
    j.qsend.unwrap().wire==j.qopen.unwrap().wire && j.rsend.unwrap().wire==j.ropen.unwrap().wire
}
pub open spec fn unmatched_origin<X:ResidentPrimitives>(a:Account,log:Seq<(Call,In,Out)>,j:LiveOrigins)->bool {
    !a.chronological(log,j) || !faithful_delivery::<X>(j)
        || different_accepted::<X>(j.qkey,j.qsend.unwrap(),j.qopen.unwrap())
        || different_accepted::<X>(j.rkey,j.rsend.unwrap(),j.ropen.unwrap())
}
/// Intervening other-seat operations can extend the global tape and all four origins.
pub proof fn submission_survives(a:Account,old_log:Seq<(Call,In,Out)>,new_log:Seq<(Call,In,Out)>,old:LiveOrigins,new:LiveOrigins)
    requires a.submitted_to(old_log,old),old_log.is_prefix_of(new_log),new.extends(old),
    ensures a.submitted_to(new_log,new),
{let i=a.submit_mark().unwrap().0;assert(old_log[i]==new_log[i]);}
}
