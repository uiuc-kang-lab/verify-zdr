// Included in the existing public_groups module so the extension reuses its
// checked pooling and event lemmas without changing the predecessor article.
pub mod robust {
use super::*;
use confined_boundary::{finite_oracle as dist,receipt_public_law as tv};

verus! {

pub type Profile=Seq<header::Observation>;
pub type Lower<M,A>=spec_fn(PublicKey<M,A>)->Law<Bytes>;
pub type Allowance<M,A>=spec_fn(PublicKey<M,A>)->nat;

// Units are source tickets times reference tickets. Each positive atom
// difference is counted once across the entire histogram, including duplicates.
pub open spec fn distance(xs:Law<Bytes>,ys:Law<Bytes>)->nat {
    let f=tv::excess_sum(xs,ys,xs);let r=tv::excess_sum(ys,xs,ys);
    if f>r {f}else{r}
}
pub open spec fn discrepancy(a:Profile,r:Profile)->nat{
    distance(public_chunks(a),public_chunks(r))
}
proof fn same_sum(xs:Law<Bytes>,pass:spec_fn(Bytes)->bool)
    ensures weight_if(xs,pass)==dist::expectation(xs,tv::indicator(pass)),
        weight_if(xs,|_:Bytes|true)==dist::weight(xs),
    decreases xs.len(),
{
    if xs.len()>0 {
        same_sum(xs.drop_last(),pass);let (x,w)=xs.last();let i=tv::indicator(pass);
        assert(dist::expectation(xs,i)==dist::expectation(xs.drop_last(),i)+w*i(x));
        if pass(x) {assert(w*i(x)==w) by(nonlinear_arith) requires i(x)==1;}
        else {assert(w*i(x)==0) by(nonlinear_arith) requires i(x)==0;}
    }
}
pub proof fn law_tests(xs:Law<Bytes>,ys:Law<Bytes>,pass:spec_fn(Bytes)->bool)
    ensures ({
        let A=dist::weight(xs);let R=dist::weight(ys);
        let x=weight_if(xs,pass);let y=weight_if(ys,pass);let e=distance(xs,ys);
        &&& x*R<=y*A+e && y*A<=x*R+e
    }),
{
    same_sum(xs,pass);same_sum(ys,pass);
    tv::test_gap(xs,ys,pass);tv::test_gap(ys,xs,pass);
}
pub proof fn projected_mass(rows:Law<header::Attempt>)
    ensures dist::weight(actual_chunks(rows))==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        projected_mass(rows.drop_last());
        assert(actual_chunks(rows).drop_last() =~= actual_chunks(rows.drop_last()));
        assert(actual_chunks(rows).last().1==rows.last().1);
    } else {assert(actual_chunks(rows).len()==0);}
}
// The predicate need not be a header test. Thus it can be chosen after the
// public reference table is known, and either table may reorder/split rows.
pub proof fn uniform(a:Profile,r:Profile,pass:spec_fn(Bytes)->bool)
    ensures ({
        let xs=public_chunks(a);let ys=public_chunks(r);let A=header::total(a);let R=header::total(r);
        let e=discrepancy(a,r);let x=weight_if(xs,pass);let y=weight_if(ys,pass);
        &&& x*R<=y*A+e && y*A<=x*R+e
    }),
{
    let xs=public_chunks(a);let ys=public_chunks(r);
    same_sum(xs,pass);same_sum(ys,pass);
    public_tallies(a,Seq::empty());public_tallies(r,Seq::empty());
    law_tests(xs,ys,pass);
}
pub open spec fn score(a:Profile,b:Option<Bytes>)->nat{action_score(a,b)}
pub proof fn offer_gap(a:Profile,r:Profile,b:Option<Bytes>)
    ensures ({
        let A=header::total(a);let R=header::total(r);let e=discrepancy(a,r);
        &&& score(a,b)<=A && score(r,b)<=R
        &&& score(a,b)*R<=score(r,b)*A+e && score(r,b)*A<=score(a,b)*R+e
    }),
{
    if let Some(s)=b {
        public_tallies(a,s);public_tallies(r,s);
        let pass=|x:Bytes|header::starts(s,x);
        uniform(a,r,pass);
        bounded(public_chunks(a),pass);bounded(public_chunks(r),pass);
    }
}
proof fn bounded(xs:Law<Bytes>,p:spec_fn(Bytes)->bool)
    ensures weight_if(xs,p)<=weight_if(xs,|_:Bytes|true),
    decreases xs.len(),
{if xs.len()>0 {bounded(xs.drop_last(),p);}}

pub open spec fn projected_cap(actual_total:nat,reference_total:nat,s:nat,e:nat)->nat{
    if reference_total==0 {actual_total} else {
        let projected=(actual_total*((reference_total-s) as nat)+e)/reference_total;
        if projected<actual_total {projected}else{actual_total}
    }
}
pub open spec fn miss_cap(a:Profile,r:Profile,b:Option<Bytes>,e:nat)->nat{
    projected_cap(header::total(a),header::total(r),score(r,b),e)
}
proof fn quotient(x:nat,total:nat,den:nat)
    requires den>0,x*den<=total,
    ensures x<=total/den,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(total as int,den as int);
    assert(0<=total%den<den);
    assert(x<=total/den) by(nonlinear_arith)
        requires den>0, x*den<=total, total==den*(total/den)+total%den, total%den<den;
}
pub proof fn cap_from_scores(actual_total:nat,reference_total:nat,v:nat,s:nat,e:nat)
    requires v<=actual_total,s<=reference_total,s*actual_total<=v*reference_total+e,
    ensures (actual_total-v) as nat<=projected_cap(actual_total,reference_total,s,e),projected_cap(actual_total,reference_total,s,e)<=actual_total,
{
    if reference_total>0 {
        let m=(actual_total-v) as nat;let n=(reference_total-s) as nat;
        assert(m*reference_total<=actual_total*n+e) by(nonlinear_arith) requires m+v==actual_total,n+s==reference_total,s*actual_total<=v*reference_total+e;
        quotient(m,actual_total*n+e,reference_total);
    }
}
pub proof fn transfer_bound(a:Profile,r:Profile,b:Option<Bytes>,e:nat)
    requires discrepancy(a,r)<=e,
    ensures (header::total(a)-score(a,b)) as nat<=miss_cap(a,r,b,e),
        miss_cap(a,r,b,e)<=header::total(a),
{
    offer_gap(a,r,b);
    cap_from_scores(header::total(a),header::total(r),score(a,b),score(r,b),e);
}

proof fn same_projection(rows:Law<header::Attempt>)
    ensures actual_chunks(rows)==crate::header_overlap::project(rows,|a:header::Attempt|header_round::source_chunk(a)),
    decreases rows.len(),
{if rows.len()>0 {same_projection(rows.drop_last());}}
pub proof fn checked_writers(rows:Law<header::Attempt>,checked:spec_fn(int,header::Attempt)->nat)
    ensures crate::header_overlap::covered(actual_chunks(rows),
        crate::header_overlap::certified_rows(rows,|a:header::Attempt|header_round::source_chunk(a),checked)),
{
    same_projection(rows);
    crate::header_overlap::partial_projection(rows,|a:header::Attempt|header_round::source_chunk(a),checked);
}

impl<Z,S,R,C,T,M,U,A> Layer<Z,S,R,C,T,M,U,A>{
    pub open spec fn real_law(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)->Law<Bytes>{
        actual_chunks(self.pool(rows,g))
    }
    pub open spec fn robust_key(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,error:Allowance<M,A>)->bool {
        let o=(self.policy)(g);
        header_round::prepared(o) && self.observed(rows,g)
            && distance(self.real_law(rows,g),public_chunks(o.profile))<=error(g)
    }
    // No public copy of the true law is required. Its weight comes directly
    // from the eligible ordinary writers at the reached causal prefixes.
    pub proof fn actual_action(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,error:Allowance<M,A>,b:Option<Bytes>)
        requires self.robust_key(rows,g,error),
        ensures ({
            let reference=(self.policy)(g).profile;let writers=self.pool(rows,g);
            let A=weight(writers);let R=header::total(reference);let e=error(g);
            let h=header::hit(writers,b);let s=score(reference,b);
            &&& A==dist::weight(self.real_law(rows,g))
            &&& h*R<=s*A+e && s*A<=h*R+e
            &&& header::miss(writers,b)<=projected_cap(A,R,s,e)
        }),
    {
        let r=(self.policy)(g).profile;let writers=self.pool(rows,g);
        let xs=self.real_law(rows,g);let ys=public_chunks(r);let A=weight(writers);let R=header::total(r);
        self.pool_lengths(rows,g);projected_mass(writers);
        let e=error(g);assert(distance(xs,ys)<=e);
        assert(A==dist::weight(xs));
        match b {
            Some(s)=>{
                let pass=|c:Bytes| header::starts(s,c);
                writer_tallies(writers,s);public_tallies(r,s);same_sum(ys,pass);law_tests(xs,ys,pass);
                bounded(ys,pass);
                let v=header::hit(writers,b);let s0=score(r,b);
                assert(R==dist::weight(ys));
                assert(weight_if(xs,pass)==v && weight_if(ys,pass)==s0);
                assert(v*R<=s0*A+distance(xs,ys));
                assert(s0*A<=v*R+distance(xs,ys));
            },
            None=>{
                waiting(writers);
                assert(header::hit(writers,b)*R==0 && score(r,b)*A==0) by(nonlinear_arith)
                    requires header::hit(writers,b)==0,score(r,b)==0;
            },
        }
        cap_from_scores(A,R,header::hit(writers,b),score(r,b),error(g));
    }
    pub open spec fn upper(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,d:Difference,error:Allowance<M,A>)->nat {
        let o=(self.policy)(g);
        match d{
            Difference::Public=>projected_cap(weight(self.pool(rows,g)),header::total(o.profile),score(o.profile,Some(o.bytes)),error(g))
                +expectation(rows,|x:Hidden<Z>|self.other_public(x,g)),
            Difference::Private=>expectation(rows,|x:Hidden<Z>|self.private_event(x,g)),
        }
    }
    pub proof fn robust_group(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,error:Allowance<M,A>)
        requires self.robust_key(rows,g,error),
        ensures self.group_hits(rows,g,Difference::Public)<=self.upper(rows,g,Difference::Public,error),
            self.group_hits(rows,g,Difference::Private)==self.upper(rows,g,Difference::Private,error),
            dist::weight(self.real_law(rows,g))==weight(self.pool(rows,g)),
    {
        let o=(self.policy)(g);let choice=Some(o.bytes);
        self.actual_action(rows,g,error,choice);
        let pubhit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,Difference::Public)}else{0nat};
        let privhit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,Difference::Private)}else{0nat};
        let missing=|x:Hidden<Z>|if self.in_group(x,g){header::miss(self.writers(x),choice)}else{0nat};
        let residue=|x:Hidden<Z>|self.other_public(x,g);let privcost=|x:Hidden<Z>|self.private_event(x,g);
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger]pubhit(rows[i].0)==missing(rows[i].0)+residue(rows[i].0) by {
            let x=rows[i].0;if self.in_group(x,g){self.local(x).decompose(self.selection(x),self.policy);}
        }
        partition(rows,pubhit,missing,residue);
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger]privhit(rows[i].0)==privcost(rows[i].0)+0nat by {
            let x=rows[i].0;if self.in_group(x,g){self.local(x).decompose(self.selection(x),self.policy);}
        }
        partition(rows,privhit,privcost,|_:Hidden<Z>|0nat);finite_oracle::constant(rows,|_:Hidden<Z>|0nat,0);
        assert(weight(rows)*0nat==0) by(nonlinear_arith);
        self.pool_mass(rows,g);
    }
    pub open spec fn certified(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,error:Allowance<M,A>)->bool {
        keys.no_duplicates() && forall|i:int|0<=i<keys.len() ==> self.robust_key(rows,#[trigger]keys[i],error)
    }
    pub open spec fn total_upper(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,d:Difference,error:Allowance<M,A>)->nat
        decreases keys.len(),
    {
        if keys.len()==0{0}else{self.total_upper(rows,keys.drop_last(),d,error)+self.upper(rows,keys.last(),d,error)}
    }
    pub open spec fn with_fallback(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,d:Difference,error:Allowance<M,A>)->nat {
        self.total_upper(rows,keys,d,error)+self.fallback(rows,keys,d)
    }
    pub proof fn robust_keys(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,d:Difference,error:Allowance<M,A>)
        requires self.certified(rows,keys,error),
        ensures self.fallback(rows,Seq::empty(),d)<=self.with_fallback(rows,keys,d,error),
            d==Difference::Private ==> self.fallback(rows,Seq::empty(),d)==self.with_fallback(rows,keys,d,error),
        decreases keys.len(),
    {
        if keys.len()>0 {
            let p=keys.drop_last();let g=keys.last();assert(keys==p.push(g));
            assert(!p.contains(g)) by {if p.contains(g){let i=p.index_of(g);assert(keys[i]==keys[keys.len()-1]);}}
            assert(p.no_duplicates());
            assert forall|i:int|0<=i<p.len() implies self.robust_key(rows,#[trigger]p[i],error) by{assert(p[i]==keys[i]);}
            self.robust_keys(rows,p,d,error);self.robust_group(rows,g,error);
            let before=|x:Hidden<Z>|if p.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
            let after=|x:Hidden<Z>|if keys.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
            let hit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,d)}else{0nat};
            assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger] before(rows[i].0)==after(rows[i].0)+hit(rows[i].0) by {
                let key=self.local(rows[i].0).key();assert(keys.contains(key)==(key==g||p.contains(key)));
            }
            partition(rows,before,after,hit);
            match d{Difference::Public=>{},Difference::Private=>{}}
        } else {assert(keys =~= Seq::<PublicKey<M,A>>::empty());}
    }
    pub proof fn robust_application(self,setup:Law<Z>,keys:Seq<PublicKey<M,A>>,error:Allowance<M,A>)
        requires self.certified(self.history(setup),keys,error),
        ensures ({
            let a=self.arm;let k=self.round;let w=a.width;let budget=self.budget();let rows=self.history(setup);
            let upper=weight(fair(w))*a.total(budget,setup,k)
                +self.with_fallback(rows,keys,Difference::Public,error)
                +self.with_fallback(rows,keys,Difference::Private,error);
            &&& a.supported(budget,setup,k+1)
            &&& a.total(budget,setup,k+1)<=upper
            &&& shared_bit::loss(a.left,a.right,trial_sampling::pairs(a.source,a.game,a.observer,a.mask,
                trial_sampling::Horizon{rounds:k+1,bits_per_round:w},setup))<=upper
            &&& weight(tickets(setup,(k+1)*w))==weight(setup)*finite_oracle::power(2,(k+1)*w)
        }),
    {
        let rows=self.history(setup);let empty=Seq::<PublicKey<M,A>>::empty();
        assert(self.table_ok(rows,empty));self.application_cost(setup,empty);
        self.robust_keys(rows,keys,Difference::Public,error);self.robust_keys(rows,keys,Difference::Private,error);
    }
    pub open spec fn covered_allowance(self,g:PublicKey<M,A>,known:Lower<M,A>,totals:Allowance<M,A>)->nat{
        let a=totals(g);let r=public_chunks((self.policy)(g).profile);let ks=known(g);
        (a*dist::weight(r)-dist::weight(crate::header_overlap::certificate(ks,r,a,ks))) as nat
    }
    pub open spec fn lower_keys(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,known:Lower<M,A>,totals:Allowance<M,A>)->bool{
        keys.no_duplicates() && forall|i:int|0<=i<keys.len() ==> ({
            let g=#[trigger]keys[i];
            &&& header_round::prepared((self.policy)(g)) && self.observed(rows,g)
            &&& totals(g)==weight(self.pool(rows,g))
            &&& crate::header_overlap::covered(self.real_law(rows,g),known(g))
        })
    }
    pub proof fn covered_groups(self,rows:Law<Hidden<Z>>,keys:Seq<PublicKey<M,A>>,known:Lower<M,A>,totals:Allowance<M,A>)
        requires self.lower_keys(rows,keys,known,totals),
        ensures self.certified(rows,keys,|g:PublicKey<M,A>|self.covered_allowance(g,known,totals)),
    {
        let allowance=|g:PublicKey<M,A>|self.covered_allowance(g,known,totals);
        assert forall|i:int|0<=i<keys.len() implies self.robust_key(rows,#[trigger]keys[i],allowance) by {
            let g=keys[i];let a=self.real_law(rows,g);let r=public_chunks((self.policy)(g).profile);
            projected_mass(self.pool(rows,g));
            crate::header_overlap::partial_coverage(a,r,known(g),|_:Bytes|true);
            assert(distance(a,r)<=allowance(g));
        }
    }
    pub proof fn coverage_application(self,setup:Law<Z>,keys:Seq<PublicKey<M,A>>,known:Lower<M,A>,totals:Allowance<M,A>)
        requires self.lower_keys(self.history(setup),keys,known,totals),
        ensures ({
            let error=|g:PublicKey<M,A>|self.covered_allowance(g,known,totals);
            let rows=self.history(setup);let a=self.arm;let k=self.round;let w=a.width;let budget=self.budget();
            let upper=weight(fair(w))*a.total(budget,setup,k)
                +self.with_fallback(rows,keys,Difference::Public,error)
                +self.with_fallback(rows,keys,Difference::Private,error);
            &&& self.certified(rows,keys,error)
            &&& a.total(budget,setup,k+1)<=upper
            &&& shared_bit::loss(a.left,a.right,trial_sampling::pairs(a.source,a.game,a.observer,a.mask,
                trial_sampling::Horizon{rounds:k+1,bits_per_round:w},setup))<=upper
            &&& weight(tickets(setup,(k+1)*w))==weight(setup)*finite_oracle::power(2,(k+1)*w)
        }),
    {
        let error=|g:PublicKey<M,A>|self.covered_allowance(g,known,totals);
        self.covered_groups(self.history(setup),keys,known,totals);
        self.robust_application(setup,keys,error);
    }

}
}
}
