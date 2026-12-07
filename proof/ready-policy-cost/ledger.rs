verus! {
pub struct Charges {
    pub attempts:nat,pub refusals:nat,pub scans:nat,pub refused_scans:nat,
    pub polls:nat,pub waits:nat,pub owner_reads:nat,pub singles:nat,
}

impl Charges {
    pub open spec fn zero()->Self {
        Self{attempts:0,refusals:0,scans:0,refused_scans:0,polls:0,waits:0,owner_reads:0,singles:0}
    }
    pub open spec fn request(self,admitted:bool,v:nat)->Self {
        Self{attempts:self.attempts+1,scans:self.scans+v,
            refusals:self.refusals+if admitted {0nat} else {1nat},
            refused_scans:self.refused_scans+if admitted {0nat} else {v},..self}
    }
    pub open spec fn decision(self,h:ReadyHeads,wait:bool,reply:bool,v:nat)->Self {
        Self{polls:self.polls+1,waits:self.waits+(if wait {1nat} else {0nat}),owner_reads:self.owner_reads+v,
            singles:self.singles+(if reply && h.owed.is_none() && !(h.shape() is Pair) {1nat} else {0nat}),..self}
    }
}

pub struct CostBoard<'a,R> {
    inner:ReadyBoard<'a,R>,stats:Ghost<Charges>,rows:Ghost<Growth>,marks:Ghost<Growth>,
}
impl<'a,R> CostBoard<'a,R> {
    pub closed spec fn inner(&self)->ReadyBoard<'a,R> {self.inner}
    pub closed spec fn bill(&self)->Charges {self.stats@}
    pub closed spec fn row_pushes(&self)->Growth {self.rows@}
    pub closed spec fn mark_pushes(&self)->Growth {self.marks@}
    pub open spec fn issued(&self)->nat {self.inner().h().stored as nat+(if self.inner().h().active {1nat} else {0nat})}

    pub closed spec fn valid(&self)->bool {
        let h=self.inner.h();let c=self.stats@;let t=self.inner.board().trace().len();
        &&& self.inner.valid()
        &&& self.rows@.tracks(h.released as nat) && self.marks@.tracks(t)
        &&& t==h.released+self.issued()+h.stored+h.delivered
        &&& c.attempts==h.released+c.refusals
        &&& c.scans==prior_slots(h.released as nat)+c.refused_scans
        &&& c.refused_scans<=c.refusals*(h.released as nat)
        &&& c.polls==self.issued()+h.delivered+c.waits
        &&& c.owner_reads+c.singles==h.delivered+(if h.owed.is_some() {1int} else {0int})
    }

    pub fn new()->(v:Self)
        ensures v.valid(),v.bill()==Charges::zero(),v.inner().h()==ReadyHeads::empty(),v.inner().board().runs().len()==0,
    {
        let inner=ReadyBoard::cost_new();
        Self{inner,stats:Ghost(Charges::zero()),rows:Ghost(Growth::zero()),marks:Ghost(Growth::zero())}
    }

    /// Return the actual result and number of row-owner inspections in this one release.
    pub fn release(&mut self,op:Scheduled<'a>)->(result:(Option<usize>,usize))
        requires old(self).valid(),
        ensures final(self).valid(),
            final(self).inner().board().preserves_selection(&old(self).inner().board()),
            result.0.is_none() ==> final(self).inner()==old(self).inner(),
            old(self).inner().board().admission_scan(owner(op),old(self).inner().board().clash(owner(op)),result.1),
            result.0 matches Some(i) ==> i==old(self).inner().h().released && result.1==i &&
                final(self).inner().board().surface()==old(self).inner().board().surface().push(Surface::Released(i,owner(op),op)),
            final(self).bill()==old(self).bill().request(result.0.is_some(),result.1 as nat),
    {
        let ghost who=owner(op); let mut visited=0;
        let id=self.inner.cost_release(op,&mut visited,&mut self.rows,&mut self.marks);
        proof {
            let oldb=old(self).inner;let h=oldb.h();let a=old(self).bill();
            self.stats=Ghost(a.request(id.is_some(),visited as nat));
            if let Some(i)=id {
                ready_append(oldb.board().trace(),Mark::Release(i,who));
                prior_step(h.released as nat);prior_step(oldb.board().trace().len());
                assert(a.refusals*(h.released+1)>=a.refusals*(h.released as nat)) by(nonlinear_arith)
                    requires a.refusals>=0;
            } else {
                assert((a.refusals+1)*(h.released as nat)==a.refusals*(h.released as nat)+h.released) by(nonlinear_arith);
            }
        }
        (id,visited)
    }

    pub fn advance(&mut self)->(result:(Movement<'a,R>,usize))
        requires old(self).valid(),
        ensures final(self).valid(),final(self).inner().board().runs()==old(self).inner().board().runs(),
            result.0.choice()==ReadyPriority::decision(0,old(self).inner().board().trace()),
            result.1==if old(self).inner().h().shape() is Pair {2int} else {0int},
            final(self).bill()==old(self).bill().decision(old(self).inner().h(),result.0 is Wait,result.0 is Reply,result.1 as nat),
            match result.0 {
                Movement::Wait=>final(self).inner()==old(self).inner(),
                Movement::Work(j)=>j.prefix()==old(self).inner().board().runs() && j.op()==old(self).inner().board().input(j.id()) &&
                    final(self).inner().board().active()==Some(j.id()) && final(self).inner().board().input(j.id())==j.op(),
                Movement::Reply(i,v)=>v==old(self).inner().board().buffered(i) &&
                    final(self).inner().board().surface()==old(self).inner().board().surface().push(Surface::Replied(i,owner(old(self).inner().board().input(i)),v)) &&
                    final(self).inner().board().preserves_selection(&old(self).inner().board()),
            },
    {
        let mut reads=0;
        let move_out=self.inner.cost_advance(&mut reads,&mut self.marks);
        proof {
            let b=old(self).inner;let h=b.h();let t=b.board().trace();
            self.stats=Ghost(old(self).stats@.decision(h,move_out is Wait,move_out is Reply,reads as nat));
            prior_step(t.len());
            match &move_out {
                Movement::Wait=>{},
                Movement::Work(j)=>{ready_append(t,Mark::Select(j.id()));}
                Movement::Reply(i,_)=>{ready_append(t,Mark::Deliver(*i));}
            }
        }
        (move_out,reads)
    }

    pub fn finish(&mut self,r:Ready<'a,R>)
        requires old(self).valid(),old(self).inner().board().belongs(&r),
        ensures final(self).valid(),final(self).bill()==old(self).bill(),
            final(self).inner().board().runs()==old(self).inner().board().runs().push(r.step()),
            final(self).inner().board().buffered(r.step().id)==r.step().answer,
            final(self).inner().board().surface()==old(self).inner().board().surface(),
    {
        self.inner.cost_finish(r,&mut self.marks);
        proof {
            let t=old(self).inner.board().trace();
            ready_append(t,Mark::Store(r.step().id));prior_step(t.len());
        }
    }

    pub proof fn prefix_budget(&self)
        requires self.valid(),
        ensures ({
            let c=self.bill();let h=self.inner().h();let n=self.inner().board().trace().len();
            &&& c.attempts==h.released+c.refusals
            &&& 2*(c.scans-c.refused_scans)==h.released*(h.released-1)
            &&& c.scans<=prior_slots(h.released as nat)+c.refusals*h.released
            &&& 2*c.scans<=h.released*(h.released-1)+2*c.refusals*h.released
            &&& c.polls==self.issued()+h.delivered+c.waits
            &&& c.owner_reads+c.singles==h.delivered+(if h.owed.is_some() {1int} else {0int})
            &&& c.owner_reads<=h.delivered+1
            &&& (h.owed.is_none() ==> c.owner_reads<=h.delivered)
            &&& self.row_pushes().appends==h.released
            &&& self.mark_pushes().appends==n && n==h.released+self.issued()+h.stored+h.delivered
            &&& 2*self.row_pushes().prior==h.released*(h.released-1)
            &&& 2*self.mark_pushes().prior==n*(n-1)
        }),
    {
        let h=self.inner.h();let c=self.bill();
        full_admission_bound(h.released as nat,c.refusals,c.refused_scans);
        last_pair_credit(c.owner_reads,c.singles,h.delivered as nat,h.owed.is_some());
        triangle_product(self.inner.h().released as nat);
        triangle_product(self.inner.board().trace().len());
    }
}

pub open spec fn moved(xs:Seq<nat>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {moved(xs.drop_last())+xs.last()}
}
pub open spec fn realloc_domain(xs:Seq<nat>)->bool {
    forall|i:int| 0<=i<xs.len() ==> #[trigger] xs[i]<=i
}
pub proof fn relocation(xs:Seq<nat>)
    requires realloc_domain(xs),
    ensures moved(xs)<=prior_slots(xs.len()),
    decreases xs.len(),
{
    if xs.len()>0 {
        assert forall|i:int| 0<=i<xs.drop_last().len() implies #[trigger] xs.drop_last()[i]<=i by {
            assert(xs.drop_last()[i]==xs[i]);
        }
        relocation(xs.drop_last());prior_step(xs.drop_last().len());
        assert(xs[xs.len()-1]<=xs.len()-1);
    }
}

pub proof fn relocated_bytes<R>(b:&CostBoard<R>,rows:Seq<nat>,marks:Seq<nat>,slot_bytes:nat,mark_bytes:nat)
    requires b.valid(),rows.len()==b.row_pushes().appends,marks.len()==b.mark_pushes().appends,
        realloc_domain(rows),realloc_domain(marks),
    ensures moved(rows)*slot_bytes+moved(marks)*mark_bytes<=
        b.row_pushes().prior*slot_bytes+b.mark_pushes().prior*mark_bytes,
{
    relocation(rows);relocation(marks);
    assert(moved(rows)*slot_bytes<=b.row_pushes().prior*slot_bytes) by(nonlinear_arith)
        requires moved(rows)<=b.row_pushes().prior,slot_bytes>=0;
    assert(moved(marks)*mark_bytes<=b.mark_pushes().prior*mark_bytes) by(nonlinear_arith)
        requires moved(marks)<=b.mark_pushes().prior,mark_bytes>=0;
}
}

verus! {
impl<'a,R> CostBoard<'a,R> {
    pub fn retained_lengths(&self)->(out:(usize,usize))
        ensures out.0==self.inner().board().count(),out.1==self.inner().board().trace().len(),
    {(self.inner.board.rows.len(),self.inner.board.events.len())}
}

pub proof fn last_pair_credit(owner_reads:nat,singles:nat,delivered:nat,owed:bool)
    requires owner_reads+singles==delivered+(if owed {1nat} else {0nat}),
    ensures owner_reads<=delivered+(if owed {1nat} else {0nat}),
{}

pub proof fn full_admission_bound(r:nat,failed:nat,failed_rows:nat)
    requires failed_rows<=failed*r,
    ensures 2*(prior_slots(r)+failed_rows)<=r*(r-1)+2*failed*r,
{
    triangle_product(r);
    assert(2*(failed*r)==2*failed*r) by(nonlinear_arith);
}
}
