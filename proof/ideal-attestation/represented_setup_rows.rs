// Occurrence-order independent identities for an exact, unnormalized finite law.
pub mod represented_rows{
use super::*;
verus! {
pub open spec fn atom<X>(xs:Law<X>,key:X)->nat decreases xs.len(){
    if xs.len()==0{0}else{atom(xs.drop_last(),key)+if xs.last().0==key{xs.last().1}else{0nat}}
}
pub open spec fn histogram<X>(xs:Law<X>,ys:Law<X>)->bool{
    forall|k:X|#[trigger]atom(xs,k)==#[trigger]atom(ys,k)
}
spec fn remove<X>(xs:Law<X>,k:X)->Law<X> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{
        let p=remove(xs.drop_last(),k);if xs.last().0==k{p}else{p.push(xs.last())}
    }
}
proof fn decompose<X>(xs:Law<X>,k:X,f:spec_fn(X)->nat)
    ensures remove(xs,k).len()<=xs.len(),xs.len()>0 && xs.last().0==k ==> remove(xs,k).len()<xs.len(),
        expectation(xs,f)==expectation(remove(xs,k),f)+atom(xs,k)*f(k),
        forall|b:X|#[trigger]atom(remove(xs,k),b)==if b==k{0nat}else{atom(xs,b)},
    decreases xs.len(),
{
    if xs.len()==0{assert(atom(xs,k)*f(k)==0) by(nonlinear_arith) requires atom(xs,k)==0;}
    else{
        let p=xs.drop_last();let row=xs.last();decompose(p,k,f);
        if row.0==k{
            assert((atom(p,k)+row.1)*f(k)==atom(p,k)*f(k)+row.1*f(k)) by(nonlinear_arith);
        }else{assert(remove(xs,k).drop_last() =~= remove(p,k));}
        assert forall|b:X|#[trigger]atom(remove(xs,k),b)==if b==k{0nat}else{atom(xs,b)} by{
            assert(atom(remove(p,k),b)==if b==k{0nat}else{atom(p,b)});if row.0==k{}else{}
        }
    }
}
pub proof fn integrate<X>(xs:Law<X>,ys:Law<X>,f:spec_fn(X)->nat)
    requires histogram(xs,ys),ensures expectation(xs,f)==expectation(ys,f),decreases xs.len()+ys.len(),
{
    if xs.len()>0 || ys.len()>0{
        let k=if xs.len()>0{xs.last().0}else{ys.last().0};
        decompose(xs,k,f);decompose(ys,k,f);
        assert forall|b:X|#[trigger]atom(remove(xs,k),b)==#[trigger]atom(remove(ys,k),b) by{
            if b!=k{assert(atom(xs,b)==atom(ys,b));}
        }
        integrate(remove(xs,k),remove(ys,k),f);assert(atom(xs,k)==atom(ys,k));
    }
}
pub proof fn projected<X,T>(xs:Law<X>,key:spec_fn(X)->T,ys:Law<T>,f:spec_fn(T)->nat)
    requires histogram(pushforward(xs,key),ys),
    ensures expectation(ys,f)==expectation(xs,|x:X|f(key(x))),weight(ys)==weight(xs),
{
    let actual=pushforward(xs,key);integrate(actual,ys,f);weighted_push(xs,key,f);
    let unit=|_:T|1nat;integrate(actual,ys,unit);
    finite_oracle::constant(actual,unit,1);finite_oracle::constant(ys,unit,1);
}
pub proof fn empty_event<X>(xs:Law<X>,f:spec_fn(X)->nat)
    ensures (expectation(xs,f)==0)==(forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> f(xs[i].0)==0),
    decreases xs.len(),
{
    if xs.len()>0{
        let p=xs.drop_last();let (x,w)=xs.last();empty_event(p,f);
        assert((w*f(x)==0)==(w==0 || f(x)==0)) by(nonlinear_arith);
        if expectation(xs,f)==0{
            assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies f(xs[i].0)==0 by{
                if i<p.len(){assert(p[i]==xs[i]);}else{assert(xs[i]==xs.last());}
            }
        }else if forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> f(xs[i].0)==0{
            assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies f(p[i].0)==0 by{assert(p[i]==xs[i]);}
            assert(xs[xs.len() as int-1]==(x,w));
        }
    }
}

// Integer re-expansion inside one signature class. If its class count is d
// and an edge carries m, multiply every occurrence by d and allocate m*w
// to an original occurrence of weight w, independent of its hidden fields.
pub open spec fn portion<X,T>(xs:Law<X>,key:spec_fn(X)->T,k:T,m:nat)->Law<X>{
    xs.map(|_:int,r:(X,nat)|(r.0,if key(r.0)==k{m*r.1}else{0nat}))
}
pub proof fn distribute<X,T>(xs:Law<X>,key:spec_fn(X)->T,k:T,m:nat)
    ensures weight(portion(xs,key,k,m))==m*atom(pushforward(xs,key),k),
        forall|i:int|0<=i<xs.len() ==> (#[trigger]portion(xs,key,k,m)[i]).0==xs[i].0 &&
            portion(xs,key,k,m)[i].1==if key(xs[i].0)==k{m*xs[i].1}else{0nat},
    decreases xs.len(),
{
    if xs.len()>0{
        let p=xs.drop_last();let (x,w)=xs.last();distribute(p,key,k,m);
        let zs=portion(xs,key,k,m);let a=pushforward(xs,key);let prior=pushforward(p,key);
        assert(zs.drop_last() =~= portion(p,key,k,m));assert(zs.last()==(x,if key(x)==k{m*w}else{0nat}));
        assert(a.drop_last() =~= prior);assert(a.last()==(key(x),w));
        if key(x)==k{
            assert(m*atom(a,k)==m*atom(prior,k)+m*w) by(nonlinear_arith) requires atom(a,k)==atom(prior,k)+w;
        }
    }else{assert(m*atom(pushforward(xs,key),k)==0) by(nonlinear_arith) requires atom(pushforward(xs,key),k)==0;}
}
proof fn pushed<X>(xs:Law<X>,r:(X,nat),k:X)
    ensures atom(xs.push(r),k)==atom(xs,k)+(if r.0==k{r.1}else{0nat}),
{assert(xs.push(r).drop_last() =~= xs);}
// Split, merge, reorder and insert zero-count rows on both sides.
pub proof fn split_merge<X>(a:X,b:X,z:X)
    ensures histogram(seq![(a,1nat),(b,2nat),(a,3nat),(z,0nat)],seq![(b,1nat),(a,4nat),(b,1nat)]),
{
    let l=Seq::<(X,nat)>::empty();let r=Seq::<(X,nat)>::empty();
    let l1=l.push((a,1nat));let l2=l1.push((b,2nat));let l3=l2.push((a,3nat));
    let r1=r.push((b,1nat));let r2=r1.push((a,4nat));
    let left=seq![(a,1nat),(b,2nat),(a,3nat),(z,0nat)];let right=seq![(b,1nat),(a,4nat),(b,1nat)];
    assert(left =~= l3.push((z,0nat)));assert(right =~= r2.push((b,1nat)));
    assert forall|k:X|#[trigger]atom(left,k)==#[trigger]atom(right,k) by{
        pushed(l,(a,1nat),k);pushed(l1,(b,2nat),k);pushed(l2,(a,3nat),k);pushed(l3,(z,0nat),k);
        pushed(r,(b,1nat),k);pushed(r1,(a,4nat),k);pushed(r2,(b,1nat),k);
    }
}

proof fn atom_test<X>(xs:Law<X>,label:X)
    ensures atom(xs,label)==expectation(xs,|x:X|if x==label{1nat}else{0nat}),decreases xs.len(),
{if xs.len()>0{atom_test(xs.drop_last(),label);}}
proof fn on_support<X>(xs:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> f(xs[i].0)==g(xs[i].0),
    ensures expectation(xs,f)==expectation(xs,g),decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();let row=xs.last();
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies f(p[i].0)==g(p[i].0) by{assert(p[i]==xs[i]);}
        on_support(p,f,g);assert(xs[xs.len() as int-1]==row);
        if row.1==0{assert(row.1*f(row.0)==row.1*g(row.0)) by(nonlinear_arith) requires row.1==0;}
    }
}
// Restoring a deterministic public trace on each observed history commutes
// with weighted aggregation, including when zero-weight rows have other data.
pub proof fn reconstruct<X,K,Y>(raw:Law<X>,table:Law<Y>,key:spec_fn(X)->K,source:spec_fn(X)->Y,
    read:spec_fn(Y)->K,restore:spec_fn(K)->Y)
    requires histogram(pushforward(raw,key),pushforward(table,read)),
        forall|i:int|0<=i<raw.len() && (#[trigger]raw[i]).1>0 ==> source(raw[i].0)==restore(key(raw[i].0)),
        forall|i:int|0<=i<table.len() && (#[trigger]table[i]).1>0 ==> table[i].0==restore(read(table[i].0)),
    ensures histogram(pushforward(raw,source),table),
{
    let xs=pushforward(raw,key);let ys=pushforward(table,read);let full=pushforward(raw,source);
    assert forall|v:Y|#[trigger]atom(full,v)==#[trigger]atom(table,v) by{
        let check=|y:Y|if y==v{1nat}else{0nat};let f=|k:K|check(restore(k));
        integrate(xs,ys,f);weighted_push(raw,key,f);weighted_push(table,read,f);
        on_support(raw,|x:X|f(key(x)),|x:X|check(source(x)));
        on_support(table,|y:Y|f(read(y)),check);weighted_push(raw,source,check);
        atom_test(full,v);atom_test(table,v);
    }
}
}
}
