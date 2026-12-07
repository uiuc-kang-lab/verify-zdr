use vstd::prelude::*;

verus! {
pub const CALL:u64=0x38a080;
pub const ALLOC:u64=0x38b0d0;
pub const RETURN:u64=0x38a084;
pub const NONNULL:u64=0x38a088;
pub const ENTER:u64=0x384130;
pub const HEAD:u64=0x384144;

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Event { Edge(u64,u64), Layout(u32), Other, Stop, Gap }
#[derive(Clone,Copy)]
pub struct Row { pub event:Event,pub occurred:u64,pub delivered:u64 }
#[derive(Clone,Copy)]
pub enum Phase { Waiting, Called, Sampled(u32), Succeeded(u32), Closed }
pub struct Capture { generation:u64,phase:Phase,last_occurred:u64,last_delivery:u64,log:Ghost<Seq<Row>> }
pub struct Permit { owner:usize,generation:u64,size:u32,when:u64 }
impl Permit {
    pub closed spec fn owner(&self)->usize {self.owner}
    pub closed spec fn generation(&self)->u64 {self.generation}
    pub closed spec fn size(&self)->u32 {self.size}
    pub closed spec fn when(&self)->u64 {self.when}
    pub(crate) fn parts(self)->(p:(usize,u64,u32))
        ensures p==(self.owner(),self.generation(),self.size()),
    {(self.owner,self.generation,self.size)}
}

pub open spec fn clock(h:Seq<Row>,r:Row)->bool {
    r.occurred<=r.delivered && (h.len()==0 ||
        (h.last().occurred<=r.occurred && h.last().delivered<=r.delivered))
}
pub open spec fn body_extent(n:u32)->bool {33<=n<=16417}
/// The size is the next owner-local delivered event after the selected BL.
/// An explicit gap, cancellation or ambiguous second size invalidates the candidate.
pub open spec fn evolve(p:Phase,r:Row)->Phase {
    match r.event {
        Event::Stop|Event::Gap=>Phase::Closed,
        Event::Edge(ENTER,HEAD)=>Phase::Closed,
        Event::Edge(CALL,ALLOC)=>match p {Phase::Waiting=>Phase::Called,_=>Phase::Closed},
        Event::Edge(RETURN,NONNULL)=>match p {Phase::Sampled(n)=>Phase::Succeeded(n),_=>Phase::Closed},
        Event::Edge(RETURN,_)=>Phase::Closed,
        Event::Layout(n)=>match p {
            Phase::Waiting=>Phase::Waiting,Phase::Called if body_extent(n)=>Phase::Sampled(n),
            Phase::Succeeded(k)=>Phase::Succeeded(k),_=>Phase::Closed,
        },
        _=>match p {Phase::Called=>Phase::Closed,_=>p},
    }
}
pub open spec fn state(h:Seq<Row>)->Phase decreases h.len() {
    if h.len()==0 {Phase::Waiting} else {
        let prefix=h.drop_last();let r=h.last();
        if clock(prefix,r) {evolve(state(prefix),r)} else {Phase::Closed}
    }
}
pub open spec fn issue(p:Phase,h:Seq<Row>,r:Row)->Option<u32>{
    if clock(h,r) && r.delivered==r.occurred && r.event==Event::Edge(ENTER,HEAD) {
        match p {Phase::Succeeded(n)=>Some(n),_=>None}
    } else {None}
}
pub open spec fn witness(h:Seq<Row>,size:u32)->bool {
    exists|i:int,j:int| 0<=i && i+1<j<h.len()
        && #[trigger] h[i].event==Event::Edge(CALL,ALLOC)
        && h[i+1].event==Event::Layout(size)
        && #[trigger] h[j].event==Event::Edge(RETURN,NONNULL)
}
pub open spec fn pending(h:Seq<Row>,size:u32)->bool {
    exists|i:int| 0<=i<i+1<h.len() && #[trigger] h[i].event==Event::Edge(CALL,ALLOC)
        && h[i+1].event==Event::Layout(size)
}
impl Capture {
    pub closed spec fn id(&self)->u64{self.generation}
    pub closed spec fn history(&self)->Seq<Row>{self.log@}
    pub closed spec fn phase(&self)->Phase{self.phase}
    pub closed spec fn valid(&self)->bool{
        let h=self.log@;
        &&& self.phase==state(h)
        &&& !(self.phase is Closed) ==> forall|i:int| 0<=i<h.len() ==> #[trigger] h[i].delivered<=self.last_delivery && h[i].occurred<=h[i].delivered
        &&& (h.len()==0 ==> self.last_occurred==0 && self.last_delivery==0)
        &&& (h.len()>0 ==> h.last().occurred==self.last_occurred && h.last().delivered==self.last_delivery)
        &&& match self.phase {
            Phase::Called=>h.len()>0 && h.last().event==Event::Edge(CALL,ALLOC),
            Phase::Sampled(n)=>body_extent(n) && pending(h,n),
            Phase::Succeeded(n)=>body_extent(n) && witness(h,n),
            _=>true,
        }
    }
    pub fn new(generation:u64)->(s:Self)
        ensures s.valid(),s.id()==generation,s.history()==Seq::<Row>::empty(),s.phase()==Phase::Waiting,
    {Capture{generation,phase:Phase::Waiting,last_occurred:0,last_delivery:0,log:Ghost(Seq::empty())}}

    fn receive(&mut self,owner:usize,r:Row)->(result:Option<Permit>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).id()==old(self).id(),
            final(self).history()==old(self).history().push(r),
            result.is_some()==issue(old(self).phase(),old(self).history(),r).is_some(),
            result matches Some(t) ==> t.owner()==owner && t.generation()==old(self).id()
                && Some(t.size())==issue(old(self).phase(),old(self).history(),r)
                && witness(old(self).history(),t.size()) && body_extent(t.size())
                && (forall|i:int| 0<=i<old(self).history().len() ==> #[trigger] old(self).history()[i].delivered<=t.when())
                && t.when()==r.delivered && t.when()==r.occurred && final(self).phase()==Phase::Closed,
    {
        let ghost h=self.log@;
        let prev=self.phase;
        let ok=r.occurred<=r.delivered && self.last_occurred<=r.occurred && self.last_delivery<=r.delivered;
        // New captures have zero clocks. Closed captures remain closed even if
        // a later delivered row has a valid clock.
        let result=match (prev,r.event) {
            (Phase::Succeeded(n),Event::Edge(ENTER,HEAD)) if ok && r.occurred==r.delivered=>
                Some(Permit{owner,generation:self.generation,size:n,when:r.delivered}),
            _=>None,
        };
        self.phase=if !ok {Phase::Closed} else {match r.event {
            Event::Stop|Event::Gap|Event::Edge(ENTER,HEAD)=>Phase::Closed,
            Event::Edge(CALL,ALLOC)=>match prev {Phase::Waiting=>Phase::Called,_=>Phase::Closed},
            Event::Edge(RETURN,NONNULL)=>match prev {Phase::Sampled(n)=>Phase::Succeeded(n),_=>Phase::Closed},
            Event::Edge(RETURN,_)=>Phase::Closed,
            Event::Layout(n)=>match prev {
                Phase::Waiting=>Phase::Waiting,Phase::Called if 33<=n && n<=16417=>Phase::Sampled(n),
                Phase::Succeeded(k)=>Phase::Succeeded(k),_=>Phase::Closed,
            },
            _=>match prev {Phase::Called=>Phase::Closed,_=>prev},
        }};
        self.last_delivery=r.delivered;self.last_occurred=r.occurred;self.log=Ghost(h.push(r));
        proof{
            let g=h.push(r);assert(g.drop_last() =~= h);
            if !(self.phase is Closed) {
                assert forall|i:int| 0<=i<g.len() implies #[trigger] g[i].delivered<=r.delivered && g[i].occurred<=g[i].delivered by {
                    if i<h.len(){assert(g[i]==h[i]);}
                }
            }
            if self.phase is Sampled {
                let n=self.phase->Sampled_0;
                if prev is Called {assert(h.last()==g[h.len()-1]);}
                else {
                    let i=choose|i:int| 0<=i<i+1<h.len() && #[trigger] h[i].event==Event::Edge(CALL,ALLOC)
                        && h[i+1].event==Event::Layout(n);
                    assert(g[i]==h[i] && g[i+1]==h[i+1]);
                }
            }
            if self.phase is Succeeded {
                let n=self.phase->Succeeded_0;
                if prev is Sampled {
                    let i=choose|i:int| 0<=i<i+1<h.len() && #[trigger] h[i].event==Event::Edge(CALL,ALLOC) && h[i+1].event==Event::Layout(n);
                    assert(g[i]==h[i] && g[i+1]==h[i+1] && g[h.len() as int]==r);
                }else{
                    let (i,j)=choose|i:int,j:int| 0<=i && i+1<j<h.len() && #[trigger] h[i].event==Event::Edge(CALL,ALLOC)
                        && h[i+1].event==Event::Layout(n) && #[trigger] h[j].event==Event::Edge(RETURN,NONNULL);
                    assert(g[i]==h[i] && g[i+1]==h[i+1] && g[j]==h[j]);
                }
            }
        }
        result
    }
}
/// The source/slot association is the previously registered public route of
/// the scheduled thread. It is not an extra field injected into a Layout.
pub fn deliver(lanes:&mut [Capture],slot:usize,generation:u64,r:Row)->(v:Option<Permit>)
    requires forall|i:int| 0<=i<old(lanes).len() ==> #[trigger] old(lanes)@[i].valid(),
    ensures final(lanes).len()==old(lanes).len(),
        forall|i:int| 0<=i<old(lanes).len() ==> #[trigger] final(lanes)@[i].valid() && final(lanes)@[i].id()==old(lanes)@[i].id(),
        forall|i:int| 0<=i<old(lanes).len() && (i!=slot || old(lanes)@[i].id()!=generation) ==> #[trigger] final(lanes)@[i]==old(lanes)@[i],
        slot<old(lanes).len() && old(lanes)@[slot as int].id()==generation ==> ({
            let s=old(lanes)@[slot as int];
            &&& final(lanes)@[slot as int].history()==s.history().push(r)
            &&& v.is_some()==issue(s.phase(),s.history(),r).is_some()
        }),
        v matches Some(t) ==> slot<old(lanes).len() && old(lanes)@[slot as int].id()==generation
            && t.generation()==generation && t.owner()==slot && body_extent(t.size()) && t.when()==r.occurred
            && r.occurred==r.delivered && r.event==Event::Edge(ENTER,HEAD)
            && witness(old(lanes)@[slot as int].history(),t.size())
            && (forall|j:int| 0<=j<old(lanes)@[slot as int].history().len() ==> #[trigger] old(lanes)@[slot as int].history()[j].delivered<=t.when()),
{
    if slot>=lanes.len() || lanes[slot].generation!=generation{return None;}
    lanes[slot].receive(slot,r)
}
/// Sufficient input chronology for every admitted size (including the empty
/// prompt), with arbitrary delivery delays before the synchronous header cut.
pub proof fn adequate(a:Row,b:Row,c:Row,d:Row,n:u32)
    requires a.event==Event::Edge(CALL,ALLOC),b.event==Event::Layout(n),c.event==Event::Edge(RETURN,NONNULL),
        d.event==Event::Edge(ENTER,HEAD),a.occurred<=a.delivered,b.occurred<=b.delivered,c.occurred<=c.delivered,
        d.occurred==d.delivered,a.occurred<=b.occurred<=c.occurred<=d.occurred,
        a.delivered<=b.delivered<=c.delivered<=d.delivered,body_extent(n),
    ensures issue(state(seq![a,b,c]),seq![a,b,c],d)==Some(n),
        state(seq![a,b,c,d])==Phase::Closed,
{
    reveal_with_fuel(state,5);
    let ab=seq![a,b];let abc=seq![a,b,c];let all=seq![a,b,c,d];
    assert(seq![a].drop_last() =~= Seq::<Row>::empty());
    assert(ab.drop_last() =~= seq![a]);assert(abc.drop_last() =~= ab);assert(all.drop_last() =~= abc);
}
pub proof fn absorbing(h:Seq<Row>,suffix:Seq<Row>)
    requires state(h)==Phase::Closed,
    ensures state(h+suffix)==Phase::Closed,
    decreases suffix.len(),
{
    if suffix.len()>0 {
        absorbing(h,suffix.drop_last());assert((h+suffix).drop_last() =~= h+suffix.drop_last());
    } else {assert(h+suffix =~= h);}
}


/// Identical occurring rows can have different deadline behavior. Only the
/// delivery time of the final row changes between these two projections.
pub proof fn delivery_matters(a:Row,b:Row,c:Row,d:Row,late:Row,n:u32)
    requires a.event==Event::Edge(CALL,ALLOC),b.event==Event::Layout(n),c.event==Event::Edge(RETURN,NONNULL),
        d.event==Event::Edge(ENTER,HEAD),a.occurred<=a.delivered,b.occurred<=b.delivered,c.occurred<=c.delivered,
        d.occurred==d.delivered,a.occurred<=b.occurred<=c.occurred<=d.occurred,
        a.delivered<=b.delivered<=c.delivered<=d.delivered,body_extent(n),
        late.event==d.event,late.occurred==d.occurred,late.delivered>late.occurred,
    ensures issue(state(seq![a,b,c]),seq![a,b,c],d)==Some(n),
        issue(state(seq![a,b,c]),seq![a,b,c],late)==None,
{adequate(a,b,c,d,n);}
}
