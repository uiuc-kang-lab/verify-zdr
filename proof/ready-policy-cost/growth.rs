verus! {
/// Sum of the old lengths just before consecutive successful appends to an empty vector.
pub open spec fn prior_slots(n:nat)->nat decreases n {
    if n==0 {0} else {prior_slots((n-1) as nat)+(n-1) as nat}
}
pub proof fn prior_step(n:nat)
    ensures prior_slots(n+1)==prior_slots(n)+n,
{}
pub proof fn triangle_product(n:nat)
    ensures 2*prior_slots(n)==n*(n-1),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        triangle_product(k);
        assert(prior_slots(n)==prior_slots(k)+k);
        assert(2*(prior_slots(k)+k)==n*(n-1)) by(nonlinear_arith)
            requires n==k+1,2*prior_slots(k)==k*(k-1);
    } else {assert(n==0 && prior_slots(n)==0);}
}

pub struct Growth { pub appends:nat, pub prior:nat }
impl Growth {
    pub open spec fn zero()->Self {Self{appends:0,prior:0}}
    pub open spec fn add(self,old_len:nat)->Self {Self{appends:self.appends+1,prior:self.prior+old_len}}
    pub open spec fn tracks(self,n:nat)->bool {self.appends==n && self.prior==prior_slots(n)}
}

fn observed_push<T>(v:&mut Vec<T>,item:T,log:&mut Ghost<Growth>)
    ensures final(v)@==old(v)@.push(item),final(log)@==old(log)@.add(old(v)@.len()),
{
    proof {*log=Ghost(log@.add(v@.len()));}
    v.push(item);
}

impl<'a,R> Board<'a,R> {
    pub closed spec fn clash(&self,who:Owner)->bool {
        exists|i:int| 0<=i<self.count() && (#[trigger] self.rows@[i]).owner==who && !(self.rows@[i].state is Delivered)
    }
    pub closed spec fn admission_scan(&self,who:Owner,collision:bool,visits:usize)->bool {
        &&& visits<=self.count()
        &&& (if !collision {visits==self.count()} else {
            &&& visits>0
            &&& self.rows@[visits-1].owner==who && !(self.rows@[visits-1].state is Delivered)
            &&& forall|j:int| 0<=j<visits-1 && (#[trigger] self.rows@[j]).owner==who ==> self.rows@[j].state is Delivered
        })
    }
}
}
