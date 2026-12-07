// This file is verified in the actual #402/#417 program, independently of the law crate.
verus! {
pub enum AddressEdge { Release(usize,Owner), Reply(usize) }
pub open spec fn address_history(m:Seq<Mark>)->Seq<AddressEdge> decreases m.len(){
    if m.len()==0 {Seq::empty()} else {
        let p=address_history(m.drop_last());
        match m.last() {
            Mark::Release(i,o)=>p.push(AddressEdge::Release(i,o)),Mark::Deliver(i)=>p.push(AddressEdge::Reply(i)),
            Mark::Select(_)|Mark::Store(_)=>p,
        }
    }
}
pub open spec fn factors<T:Selector>(s:u64,p:spec_fn(Seq<AddressEdge>)->Choice)->bool{
    forall|m:Seq<Mark>| #[trigger]T::decision(s,m)==p(address_history(m))
}
pub open spec fn emitted<'a,R>(old:Seq<Surface<'a,R>>,new:Seq<Surface<'a,R>>,turn:Turn<R>,address:spec_fn(usize)->Owner)->bool{
    match turn{
        Turn::Wait|Turn::Served(_,_)|Turn::Delivered(_,None)=>new==old,
        Turn::Delivered(i,Some(answer))=>new==old.push(Surface::Replied(i,address(i),answer)),
    }
}
pub fn paired_turn<'a,G:TrafficOracle,J:TrafficOracle,P:PublicProjection,H:Digest,T:Selector>(
    l:&mut Causal<'a,G,P,H,T>,r:&mut Causal<'a,J,P,H,T>,Ghost(read):Ghost<spec_fn(Seq<AddressEdge>)->Choice>)
    ->(pair:(Turn<G::Reply>,Turn<J::Reply>))
    where G::Reply:SecondReply,J::Reply:SecondReply,
    requires old(l).valid(),old(r).valid(),old(l).seed()==old(r).seed(),
        ({let a=old(l).arbiter().board().trace();let b=old(r).arbiter().board().trace();
          a==b || (address_history(a)==address_history(b) && factors::<T>(old(l).seed(),read))}),
    ensures pair.0.choice()==pair.1.choice(),
        emitted(old(l).arbiter().board().surface(),final(l).arbiter().board().surface(),pair.0,|i:usize|owner(final(l).arbiter().board().input(i))),
        emitted(old(r).arbiter().board().surface(),final(r).arbiter().board().surface(),pair.1,|i:usize|owner(final(r).arbiter().board().input(i))),
{
    let x=l.turn();let y=r.turn();(x,y)
}
pub fn release_edge<'a,G:TrafficOracle,P:PublicProjection,H:Digest,T:Selector>(
    target:&mut Causal<'a,G,P,H,T>,op:Scheduled<'a>)->(id:Option<usize>) where G::Reply:SecondReply,
    requires old(target).valid(),
    ensures match id{None=>final(target).arbiter().board().surface()==old(target).arbiter().board().surface(),
                     Some(i)=>final(target).arbiter().board().surface()==old(target).arbiter().board().surface()
                         .push(Surface::Released(i,owner(op),op))},
{target.release(op)}
pub proof fn hidden_readiness_counterexample()
    ensures ({
        let a=seq![Mark::Release(0,Owner::Server(1)),Mark::Release(1,Owner::Server(0))];
        let b=a.push(Mark::Select(0)).push(Mark::Store(0));
        &&& address_history(a)==address_history(b)
        &&& TwoHandles::decision(0,a)==Choice::Serve(0)
        &&& TwoHandles::decision(0,b)==Choice::Serve(1)
    }),
{
    let a=seq![Mark::Release(0,Owner::Server(1)),Mark::Release(1,Owner::Server(0))];
    let selected=a.push(Mark::Select(0));let b=selected.push(Mark::Store(0));
    assert(b.drop_last() =~= selected);assert(selected.drop_last() =~= a);
    assert(b.last()==Mark::Store(0) && selected.last()==Mark::Select(0));
    assert(address_history(b)==address_history(selected));assert(address_history(selected)==address_history(a));
    assert(a.len()==2 && b.len()==4);
    assert(0u64%2==0);

}

}
