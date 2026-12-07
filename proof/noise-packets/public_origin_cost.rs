// Proof-only accounting at the source operations in predicts and same_bytes.
verus! {
pub struct OriginWork {pub visits:nat,pub comparisons:nat}
impl OriginWork {
    pub open spec fn zero()->Self {Self{visits:0,comparisons:0}}
    pub open spec fn plus(self,other:Self)->Self {
        Self{visits:self.visits+other.visits,comparisons:self.comparisons+other.comparisons}
    }
}
pub open spec fn row_comparisons(sent:Option<(Call,Seq<u8>)>,receiver:Call,wire:Seq<u8>)->nat {
    match sent {
        Some((s,b)) if peer(s,receiver)=>confined_boundary::policy::compared_pairs(b,wire),
        _=>0,
    }
}
pub open spec fn scan_comparisons(sends:Seq<Option<(Call,Seq<u8>)>>,receiver:Call,wire:Seq<u8>)->nat
    decreases sends.len(),
{
    if sends.len()==0 {0} else {
        scan_comparisons(sends.drop_last(),receiver,wire)+row_comparisons(sends.last(),receiver,wire)
    }
}
pub open spec fn call_work(sends:Seq<Option<(Call,Seq<u8>)>>,receiver:Call,input:In)->OriginWork {
    match public_input(receiver,input) {
        Some(w)=>OriginWork{visits:sends.len(),comparisons:scan_comparisons(sends,receiver,w)},
        None=>OriginWork::zero(),
    }
}
pub open spec fn incoming_len(c:Call,i:In)->nat {
    match public_input(c,i) {Some(w)=>w.len(),None=>0}
}
pub open spec fn incoming_bytes(rows:WireLog)->nat decreases rows.len(), {
    if rows.len()==0 {0} else {
        let (c,i,_)=rows.last();
        incoming_bytes(rows.drop_last())+incoming_len(c,i)
    }
}
pub open spec fn origin_total(rows:WireLog)->OriginWork decreases rows.len(), {
    if rows.len()==0 {OriginWork::zero()} else {
        let prior=rows.drop_last();let (c,i,_)=rows.last();
        origin_total(prior).plus(call_work(public_sends(prior),c,i))
    }
}
pub proof fn per_scan_bound(sends:Seq<Option<(Call,Seq<u8>)>>,c:Call,w:Seq<u8>)
    ensures scan_comparisons(sends,c,w)<=sends.len()*w.len(),
    decreases sends.len(),
{
    if sends.len()>0 {
        let prev=sends.drop_last();per_scan_bound(prev,c,w);
        if let Some((s,b))=sends.last() {confined_boundary::policy::compared_pairs_bound(b,w);}
        let n=prev.len();let m=w.len();
        assert(n*m+m==(n+1)*m) by(nonlinear_arith);
    }
}
pub proof fn aggregate_bound(rows:WireLog)
    ensures origin_total(rows).visits<=rows.len()*rows.len(),
        origin_total(rows).comparisons<=rows.len()*incoming_bytes(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();let n=prior.len();let b=incoming_bytes(prior);
        let (c,i,_)=rows.last();let m=incoming_len(c,i);
        aggregate_bound(prior);
        if let Some(w)=public_input(c,i) {per_scan_bound(public_sends(prior),c,w);}
        assert(call_work(public_sends(prior),c,i).comparisons<=n*m);
        assert(n*n+n<=(n+1)*(n+1)) by(nonlinear_arith);
        assert(n*b+n*m<=(n+1)*(b+m)) by(nonlinear_arith);
    }
}
impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P> {
    pub closed spec fn origin_work(&self)->OriginWork {self.origin_cost@}
    pub proof fn origin_work_bound(&self)
        requires self.valid(),
        ensures self.origin_work()==origin_total(self.applications()),
            self.origin_work().visits<=self.applications().len()*self.applications().len(),
            self.origin_work().comparisons<=self.applications().len()*incoming_bytes(self.applications()),
    {aggregate_bound(self.applications());}
}
}
