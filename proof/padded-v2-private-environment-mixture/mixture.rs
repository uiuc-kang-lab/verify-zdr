//! Fix the private tape while retaining the actual installed stopped experiment.
use crate::{common, designation as law, hybrid, ideal_sender as sender, joint, mixed, ordinary,
    raw_driver as raw};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, traffic, workers};
use vstd::{prelude::*, seq_lib::*};

verus! {

#[verifier::reject_recursive_types(E)]
pub struct Private<E> {
    pub consult: spec_fn(E, raw::Full) -> (Option<(joint::Bytes,joint::Bytes)>,mixed::Trace),
    pub ballot: spec_fn(E,raw::Full,Map<nat,joint::Bytes>,Map<nat,Seq<joint::PrivateReply>>) -> (bool,mixed::Trace),
}

pub open spec fn bind<E>(z:Private<E>, tape:E) -> common::Environment {
    common::Environment {
        env: |h| (z.consult)(tape,h),
        vote: |h,saved,inbox| (z.ballot)(tape,h,saved,inbox),
    }
}

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(Seed)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(G)]
pub struct Fixed<A,Seed,E,G> {
    pub install: common::Installation<A,Seed,G>,
    pub host: A,
    pub private: Private<E>,
}

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(G)]
pub struct Resource<P:Primitives,G> {
    pub setup: common::Setup<P,G>,
    pub roster: hybrid::Roster,
    pub row: workers::Rows,
}
pub type Trial<Seed,P,G> = (Seed,Resource<P,G>);
pub type Block<Seed,E,P,G> = (E,law::Law<Trial<Seed,P,G>>);
pub type Original<Seed,E,P,G> = law::Law<(E,Trial<Seed,P,G>)>;

pub open spec fn connected<A,Seed,E,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, tape:E, trial:Trial<Seed,P,G>,
) -> common::Source<P,G> {
    let a=(fixed.install.code)(fixed.host);
    common::connect(a,trial.0,bind(fixed.private,tape),trial.1.setup.service)
}

pub proof fn original_host<A,Seed,E,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, tape:E, x:Trial<Seed,P,G>, h:raw::Public, signal:joint::Bytes,
)
    ensures ({
        let a=(fixed.install.code)(fixed.host);
        (connected(fixed,tape,x).observer.host)(h,signal)==(a.host)(x.0,h,signal)
    }),
{}

pub open spec fn score<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, tape:E, x:Trial<Seed,P,G>, simulated:bool,
) -> nat {
    let res=x.1;
    let channels=hybrid::channels::<N>(res.roster,res.row,false);
    if simulated {
        workers::value(common::session::<_,_,D,_,_>(fixed.install,fixed.host,x.0,
            res.setup,bind(fixed.private,tape),sender::retained_epochs(channels)))
    } else {
        let p=connected(fixed,tape,x);
        hybrid::vote(channels,ordinary::driver::<D,_,_,_,_>(p),common::fresh(p,res.setup).app,res.setup.fuel)
    }
}

pub open spec fn discrepancy<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, tape:E, x:Trial<Seed,P,G>,
) -> nat {
    let res=x.1;
    let p=connected(fixed,tape,x);
    let s=common::fresh(p,res.setup);
    let a=(fixed.install.code)(fixed.host);
    let cs=hybrid::channels::<N>(res.roster,res.row,false);
    workers::value(common::first::<_,D,_,_>(a,x.0,cs,p,crate::machine::initial(s.app,cs.len()),s,
        res.setup.fuel,0).is_some())
}

pub proof fn actual_trial<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, tape:E, x:Trial<Seed,P,G>,
)
    ensures ({
        let l=score::<_,_,_,N,D,_,_>(fixed,tape,x,false);
        let r=score::<_,_,_,N,D,_,_>(fixed,tape,x,true);
        let e=discrepancy::<_,_,_,N,D,_,_>(fixed,tape,x);
        l <= r+e && r <= l+e
    }),
{
    hide(common::first);
    hide(common::session);
    common::fresh_session::<_,_,N,D,_,_>(fixed.install,fixed.host,x.0,x.1.setup,
        bind(fixed.private,tape),x.1.roster,x.1.row);
}

pub open spec fn at_tape<S,E,P:Primitives,G>(f:spec_fn((E,Trial<S,P,G>))->nat,e:E)
    -> spec_fn(Trial<S,P,G>)->nat {
    |x:Trial<S,P,G>| f((e,x))
}

pub open spec fn scoring<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, simulated:bool,
) -> spec_fn((E,Trial<Seed,P,G>))->nat {
    |entry:(E,Trial<Seed,P,G>)| score::<_,_,_,N,D,_,_>(fixed,entry.0,entry.1,simulated)
}

pub open spec fn count<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, block:Block<Seed,E,P,G>, simulated:bool,
) -> nat {
    law::sum(block.1,at_tape(scoring::<_,_,_,N,D,_,_>(fixed,simulated),block.0))
}

pub open spec fn risk<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, block:Block<Seed,E,P,G>,
) -> nat {
    law::sum(block.1,|x:Trial<Seed,P,G>| discrepancy::<_,_,_,N,D,_,_>(fixed,block.0,x))
}

pub proof fn conditional_trial_bound<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, block:Block<Seed,E,P,G>,
)
    ensures ({
        let l=count::<_,_,_,N,D,_,_>(fixed,block,false);
        let r=count::<_,_,_,N,D,_,_>(fixed,block,true);
        let e=risk::<_,_,_,N,D,_,_>(fixed,block);
        l <= r+e && r <= l+e
    }),
    decreases block.1.len(),
{
    hide(score);
    hide(discrepancy);
    if block.1.len()>0 {
        conditional_trial_bound::<_,_,_,N,D,_,_>(fixed,(block.0,block.1.drop_last()));
        let (x,w)=block.1.last();
        actual_trial::<_,_,_,N,D,_,_>(fixed,block.0,x);
        let l=score::<_,_,_,N,D,_,_>(fixed,block.0,x,false);
        let r=score::<_,_,_,N,D,_,_>(fixed,block.0,x,true);
        let e=discrepancy::<_,_,_,N,D,_,_>(fixed,block.0,x);
        assert(w*l<=w*r+w*e && w*r<=w*l+w*e) by(nonlinear_arith)
            requires l<=r+e, r<=l+e;
    }
}

pub open spec fn label<S,E,P:Primitives,G>(block:Block<S,E,P,G>) -> Original<S,E,P,G> {
    block.1.map_values(|row:(Trial<S,P,G>,nat)| ((block.0,row.0),row.1))
}

pub open spec fn flatten<S,E,P:Primitives,G>(blocks:Seq<Block<S,E,P,G>>) -> Original<S,E,P,G>
    decreases blocks.len(),
{
    if blocks.len()==0 { seq![] }
    else { flatten(blocks.drop_last())+label(blocks.last()) }
}

pub open spec fn fold<B>(blocks:Seq<B>, term:spec_fn(B)->nat) -> nat
    decreases blocks.len(),
{
    if blocks.len()==0 {0} else { fold(blocks.drop_last(),term)+term(blocks.last()) }
}

proof fn sum_append<X>(a:law::Law<X>, b:law::Law<X>, f:spec_fn(X)->nat)
    ensures law::sum(a+b,f)==law::sum(a,f)+law::sum(b,f),
    decreases b.len(),
{
    if b.len()>0 {
        sum_append(a,b.drop_last(),f);
        assert((a+b).drop_last() =~= a+b.drop_last());
    } else { assert(a+b =~= a); }
}

proof fn label_sum<S,E,P:Primitives,G>(block:Block<S,E,P,G>, f:spec_fn((E,Trial<S,P,G>))->nat)
    ensures law::sum(label(block),f)==law::sum(block.1,at_tape(f,block.0)),
    decreases block.1.len(),
{
    if block.1.len()>0 {
        let prev=(block.0,block.1.drop_last());
        label_sum(prev,f);
        assert(label(block).drop_last() =~= label(prev));
        assert(label(block).last()==((block.0,block.1.last().0),block.1.last().1));
    }
}

pub proof fn flatten_sum<S,E,P:Primitives,G>(blocks:Seq<Block<S,E,P,G>>, f:spec_fn((E,Trial<S,P,G>))->nat)
    ensures law::sum(flatten(blocks),f)
        ==fold(blocks,|b:Block<S,E,P,G>| law::sum(b.1,at_tape(f,b.0))),
    decreases blocks.len(),
{
    if blocks.len()>0 {
        flatten_sum(blocks.drop_last(),f);
        label_sum(blocks.last(),f);
        sum_append(flatten(blocks.drop_last()),label(blocks.last()),f);
    }
}

proof fn sum_removed<X>(xs:law::Law<X>,i:int,f:spec_fn(X)->nat)
    requires 0<=i<xs.len(),
    ensures law::sum(xs,f)==law::sum(xs.remove(i),f)+xs[i].1*f(xs[i].0),
    decreases xs.len(),
{
    if i==xs.len()-1 {
        assert(xs.remove(i) =~= xs.drop_last());
        assert(xs.last()==xs[i]);
    } else {
        let prior=xs.drop_last();
        sum_removed(prior,i,f);
        assert(xs.remove(i).drop_last() =~= prior.remove(i));
        assert(xs.remove(i).last()==xs.last());
        assert(prior[i]==xs[i]);
    }
}

proof fn sum_permuted<X>(original:law::Law<X>, grouped:law::Law<X>, f:spec_fn(X)->nat)
    requires original.to_multiset()==grouped.to_multiset(),
    ensures law::sum(original,f)==law::sum(grouped,f),
    decreases grouped.len(),
{
    to_multiset_len(original);
    to_multiset_len(grouped);
    if grouped.len()>0 {
        let v=grouped.last();
        assert(grouped[grouped.len()-1]==v);
        assert(grouped.contains(v));
        to_multiset_contains(grouped,v);
        to_multiset_contains(original,v);
        let i=choose|i:int| 0<=i<original.len() && original[i]==v;
        sum_removed(original,i,f);
        to_multiset_remove(original,i);
        to_multiset_remove(grouped,grouped.len()-1);
        assert(grouped.remove(grouped.len()-1) =~= grouped.drop_last());
        sum_permuted(original.remove(i),grouped.drop_last(),f);
    }
}

pub open spec fn compare(l:nat,r:nat,den:nat,allow:nat) -> bool {
    den*l<=den*r+allow && den*r<=den*l+allow
}

pub open spec fn mass<X>(rows:law::Law<X>) -> nat { law::sum(rows,law::units()) }

pub proof fn fold_uniform<S,E,P:Primitives,G>(
    blocks:Seq<Block<S,E,P,G>>, left:spec_fn((E,Trial<S,P,G>))->nat, right:spec_fn((E,Trial<S,P,G>))->nat,
    den:nat, cap:nat,
)
    requires forall|i:int| 0<=i<blocks.len() ==> ({
        let b=#[trigger] blocks[i];
        compare(law::sum(b.1,at_tape(left,b.0)),
                law::sum(b.1,at_tape(right,b.0)),den,cap*mass(b.1))
    }),
    ensures compare(law::sum(flatten(blocks),left),law::sum(flatten(blocks),right),den,cap*mass(flatten(blocks))),
    decreases blocks.len(),
{
    if blocks.len()>0 {
        let before=blocks.drop_last();
        assert forall|i:int| 0<=i<before.len() implies ({
            let b=#[trigger] before[i];
            compare(law::sum(b.1,at_tape(left,b.0)),
                    law::sum(b.1,at_tape(right,b.0)),den,cap*mass(b.1))
        }) by { assert(before[i]==blocks[i]); }
        fold_uniform(before,left,right,den,cap);
        let b=blocks.last();
        assert(b==blocks[blocks.len()-1]);
        label_sum(b,left);
        label_sum(b,right);
        label_sum(b,law::units());
        sum_append(flatten(before),label(b),left);
        sum_append(flatten(before),label(b),right);
        sum_append(flatten(before),label(b),law::units());
        let l=law::sum(flatten(before),left);
        let r=law::sum(flatten(before),right);
        let m=mass(flatten(before));
        let x=law::sum(label(b),left);
        let y=law::sum(label(b),right);
        let n=mass(label(b));
        let unit=law::units::<(E,Trial<S,P,G>)>();
        assert(at_tape(unit,b.0) =~= law::units::<Trial<S,P,G>>());
        assert(n==mass(b.1));
        assert(compare(l+x,r+y,den,cap*(m+n))) by(nonlinear_arith)
            requires compare(l,r,den,cap*m), compare(x,y,den,cap*n);
    }
}

pub open spec fn accepted<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, original:Original<Seed,E,P,G>, simulated:bool,
) -> nat {
    law::sum(original,scoring::<_,_,_,N,D,_,_>(fixed,simulated))
}

// One universal deterministic guarantee under the same installed code lifts to every
// supported original joint family when each block carries its true conditional weights.
pub proof fn original_joint<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, original:Original<Seed,E,P,G>, blocks:Seq<Block<Seed,E,P,G>>, den:nat, cap:nat,
)
    requires den>0, mass(original)>0, original.to_multiset()==flatten(blocks).to_multiset(),
        forall|i:int| 0<=i<blocks.len() ==> ({
            let b=#[trigger] blocks[i];
            compare(count::<_,_,_,N,D,_,_>(fixed,b,false),count::<_,_,_,N,D,_,_>(fixed,b,true),den,cap*mass(b.1))
        }),
    ensures compare(accepted::<_,_,_,N,D,_,_>(fixed,original,false),
        accepted::<_,_,_,N,D,_,_>(fixed,original,true),den,cap*mass(original)),
{
    hide(score);
    let l=scoring::<_,_,_,N,D,_,_>(fixed,false);
    let r=scoring::<_,_,_,N,D,_,_>(fixed,true);
    assert forall|i:int| 0<=i<blocks.len() implies ({
        let b=#[trigger] blocks[i];
        compare(law::sum(b.1,at_tape(l,b.0)),
                law::sum(b.1,at_tape(r,b.0)),den,cap*mass(b.1))
    }) by {};
    fold_uniform(blocks,l,r,den,cap);
    sum_permuted(original,flatten(blocks),l);
    sum_permuted(original,flatten(blocks),r);
    sum_permuted(original,flatten(blocks),law::units());
}

pub proof fn original_first_budget<A,Seed,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,Seed,E,G>, original:Original<Seed,E,P,G>, blocks:Seq<Block<Seed,E,P,G>>, den:nat, cap:nat,
)
    requires den>0, mass(original)>0, original.to_multiset()==flatten(blocks).to_multiset(),
        forall|i:int| 0<=i<blocks.len() ==> ({
            let b=#[trigger] blocks[i];
            den*risk::<_,_,_,N,D,_,_>(fixed,b)<=cap*mass(b.1)
        }),
    ensures compare(accepted::<_,_,_,N,D,_,_>(fixed,original,false),
        accepted::<_,_,_,N,D,_,_>(fixed,original,true),den,cap*mass(original)),
{
    hide(score);
    hide(discrepancy);
    assert forall|i:int| 0<=i<blocks.len() implies ({
        let b=#[trigger] blocks[i];
        compare(count::<_,_,_,N,D,_,_>(fixed,b,false),count::<_,_,_,N,D,_,_>(fixed,b,true),den,cap*mass(b.1))
    }) by {
        let b=blocks[i];
        conditional_trial_bound::<_,_,_,N,D,_,_>(fixed,b);
        let l=count::<_,_,_,N,D,_,_>(fixed,b,false);
        let r=count::<_,_,_,N,D,_,_>(fixed,b,true);
        let e=risk::<_,_,_,N,D,_,_>(fixed,b);
        let allowance=cap*mass(b.1);
        assert(compare(l,r,den,allowance)) by(nonlinear_arith)
            requires l<=r+e, r<=l+e, den*e<=allowance;
    }
    original_joint::<_,_,_,N,D,_,_>(fixed,original,blocks,den,cap);
}

pub open spec fn attach<S,P:Primitives,G>(
    seeds:law::Law<S>, res:(Resource<P,G>,nat),
) -> law::Law<Trial<S,P,G>> {
    seeds.map_values(|row:(S,nat)| ((row.0,res.0),res.1*row.1))
}

pub open spec fn product<S,P:Primitives,G>(
    seeds:law::Law<S>, resources:law::Law<Resource<P,G>>,
) -> law::Law<Trial<S,P,G>>
    decreases resources.len(),
{
    if resources.len()==0 { seq![] }
    else { product(seeds,resources.drop_last())+attach(seeds,resources.last()) }
}

pub open spec fn independent<A,S,E,P:Primitives,G>(
    fixed:Fixed<A,S,E,G>, private:law::Law<E>, resources:law::Law<Resource<P,G>>,
) -> Seq<Block<S,E,P,G>> {
    let seeds=(fixed.install.coins)(fixed.host);
    private.map_values(|e:(E,nat)| {
        let weighted=resources.map_values(|r:(Resource<P,G>,nat)| (r.0,e.1*r.1));
        (e.0,product(seeds,weighted))
    })
}

proof fn attach_seed<S,P:Primitives,G>(seeds:law::Law<S>, res:(Resource<P,G>,nat), f:spec_fn(S)->nat)
    ensures law::sum(attach(seeds,res),|x:Trial<S,P,G>| f(x.0))==res.1*law::sum(seeds,f),
    decreases seeds.len(),
{
    let a=attach(seeds,res);
    let projected=|x:Trial<S,P,G>| f(x.0);
    if seeds.len()>0 {
        let prev=seeds.drop_last();
        attach_seed(prev,res,f);
        assert(a.drop_last() =~= attach(prev,res));
        let (s,w)=seeds.last();
        let n=law::sum(prev,f);
        assert(law::sum(seeds,f)==n+w*f(s));
        assert(law::sum(attach(prev,res),projected)==res.1*n);
        assert(a.last()==((s,res.0),res.1*w));
        assert(law::sum(a,projected)==law::sum(attach(prev,res),projected)+(res.1*w)*f(s));
        let term=(res.1*w)*f(s);
        let projected_sum=law::sum(a,projected);
        let seed_total=law::sum(seeds,f);
        assert(projected_sum==res.1*n+term);
        assert(projected_sum==res.1*seed_total) by(nonlinear_arith)
            requires projected_sum==res.1*n+term, term==(res.1*w)*f(s), seed_total==n+w*f(s);
    } else {
        assert(a.len()==0 && law::sum(a,projected)==0);
        assert(law::sum(seeds,f)==0);
        assert(res.1*law::sum(seeds,f)==0) by(nonlinear_arith)
            requires law::sum(seeds,f)==0;
    }
    assert(law::sum(a,projected)==res.1*law::sum(seeds,f));
}

pub proof fn product_seed<S,P:Primitives,G>(
    seeds:law::Law<S>, resources:law::Law<Resource<P,G>>, f:spec_fn(S)->nat,
)
    ensures law::sum(product(seeds,resources),|x:Trial<S,P,G>| f(x.0))==mass(resources)*law::sum(seeds,f),
    decreases resources.len(),
{
    if resources.len()>0 {
        let prev=resources.drop_last();
        let res=resources.last();
        let s=law::sum(seeds,f);
        let n=mass(prev);
        product_seed(seeds,prev,f);
        attach_seed(seeds,res,f);
        sum_append(product(seeds,prev),attach(seeds,res),|x:Trial<S,P,G>| f(x.0));
        assert(mass(resources)==n+res.1);
        assert((n+res.1)*s==n*s+res.1*s) by(nonlinear_arith);
    } else { assert(mass(resources)==0); }
}

pub proof fn independent_seed<A,S,E,P:Primitives,G>(
    fixed:Fixed<A,S,E,G>, private:law::Law<E>, resources:law::Law<Resource<P,G>>, i:int, f:spec_fn(S)->nat,
)
    requires 0<=i<private.len(),
    ensures ({
        let seeds=(fixed.install.coins)(fixed.host);
        let b=independent(fixed,private,resources)[i];
        let scale=mass(resources.map_values(|r:(Resource<P,G>,nat)| (r.0,private[i].1*r.1)));
        &&& b.0==private[i].0
        &&& law::sum(b.1,|x:Trial<S,P,G>| f(x.0))==scale*law::sum(seeds,f)
    }),
{
    let weighted=resources.map_values(|r:(Resource<P,G>,nat)| (r.0,private[i].1*r.1));
    product_seed((fixed.install.coins)(fixed.host),weighted,f);
}

pub proof fn independent_original<A,S,E,N:noise::Primitives,D:Hash,P:Primitives,G>(
    fixed:Fixed<A,S,E,G>, original:Original<S,E,P,G>, private:law::Law<E>,
    resources:law::Law<Resource<P,G>>, den:nat, cap:nat,
)
    requires den>0, mass(original)>0,
        original.to_multiset()==flatten(independent(fixed,private,resources)).to_multiset(),
        forall|i:int| 0<=i<private.len() ==> ({
            let b=#[trigger] independent(fixed,private,resources)[i];
            compare(count::<_,_,_,N,D,_,_>(fixed,b,false),count::<_,_,_,N,D,_,_>(fixed,b,true),den,cap*mass(b.1))
        }),
    ensures compare(accepted::<_,_,_,N,D,_,_>(fixed,original,false),
        accepted::<_,_,_,N,D,_,_>(fixed,original,true),den,cap*mass(original)),
{
    let blocks=independent(fixed,private,resources);
    assert(blocks.len()==private.len());
    original_joint::<_,_,_,N,D,_,_>(fixed,original,blocks,den,cap);
}

} // verus!
