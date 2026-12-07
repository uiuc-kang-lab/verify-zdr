//! Count the independent 32-byte outputs of the one-target ideal experiment.
use vstd::prelude::*;
use crate::{first,finite,reduction as k};
verus! {
pub type F=spec_fn(k::Pair)->nat;
pub open spec fn width()->nat {finite::power(256,32)}
pub open spec fn unused()->nat {finite::power(256,64)}
pub open spec fn separate(f:F)->nat {
    finite::sum(width(),|x:nat|finite::sum(width(),|y:nat|f((finite::bytes(x,32),finite::bytes(y,32)))))
}
pub proof fn power(a:nat,b:nat)
    ensures finite::power(256,a+b)==finite::power(256,a)*finite::power(256,b),decreases b,
{
    if b>0 {
        let k=(b-1) as nat;power(a,k);
        assert(finite::power(256,a+b)==256*finite::power(256,a+k));
        assert(256*(finite::power(256,a)*finite::power(256,k))==finite::power(256,a)*(256*finite::power(256,k))) by(nonlinear_arith);
        assert(finite::power(256,b)==256*finite::power(256,k));
    }else{
        assert(finite::power(256,b)==1);
        assert(finite::power(256,a)*1==finite::power(256,a)) by(nonlinear_arith);
    }
}
pub proof fn rank_concat(x:k::Bytes,y:k::Bytes)
    ensures finite::rank(x+y)==finite::rank(x)*finite::power(256,y.len())+finite::rank(y),decreases y.len(),
{
    if y.len()>0 {
        let p=y.drop_last();
        rank_concat(x,p);
        assert((x+y).drop_last() =~= x+p);
        assert((x+y).last()==y.last());
        assert(finite::power(256,y.len())==256*finite::power(256,p.len()));
        assert(256*(finite::rank(x)*finite::power(256,p.len())+finite::rank(p))==
            finite::rank(x)*(256*finite::power(256,p.len()))+256*finite::rank(p)) by(nonlinear_arith);
        assert(finite::rank(x+y)==256*finite::rank(x+p)+y.last() as nat);
        assert(finite::rank(y)==256*finite::rank(p)+y.last() as nat);
    }else{
        assert(x+y =~= x);assert(finite::rank(y)==0 && finite::power(256,y.len())==1);
        assert(finite::rank(x)*1==finite::rank(x)) by(nonlinear_arith);
    }
}
pub proof fn coordinates(slack:nat,x:nat,y:nat)
    requires slack<unused(),x<width(),y<width(),
    ensures first::words((slack*width()+x)*width()+y)==(finite::bytes(x,32),finite::bytes(y,32)),
{
    let z=finite::bytes(slack,64);let a=finite::bytes(x,32);let b=finite::bytes(y,32);
    finite::rank_roundtrip(slack,64);finite::rank_roundtrip(x,32);finite::rank_roundtrip(y,32);
    rank_concat(z,a);rank_concat(z+a,b);
    let tape=z+a+b;
    finite::byte_roundtrip(tape);
    assert(tape.subrange(64,96) =~= a);assert(tape.subrange(96,128) =~= b);
}
proof fn append(start:nat,n:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(start+n,f)==finite::sum(start,f)+finite::sum(n,|j:nat|f(start+j)),
    decreases n,
{if n>0 {append(start,(n-1) as nat,f);assert(start+n-1==start+(n-1));}}
proof fn split(n:nat,m:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(n*m,f)==finite::sum(n,|i:nat|finite::sum(m,|j:nat|f(i*m+j))),decreases n,
{
    if n>0 {
        let p=(n-1) as nat;
        split(p,m,f);append(p*m,m,f);
        assert(n*m==p*m+m) by(nonlinear_arith) requires n==p+1;
    }else{assert(n*m==0) by(nonlinear_arith) requires n==0;}
}
proof fn constant(n:nat,c:nat)
    ensures finite::sum(n,|_:nat|c)==n*c,decreases n,
{if n>0 {let p=(n-1) as nat;constant(p,c);assert(n*c==p*c+c) by(nonlinear_arith) requires n==p+1;}else{assert(n*c==0) by(nonlinear_arith) requires n==0;}}
pub proof fn grid(f:F)
    ensures finite::sum(k::space(1),|d:nat|f(first::words(d)))==unused()*separate(f),
{
    hide(first::words);hide(finite::rank);hide(finite::bytes);hide(finite::power);
    let w=width();let u=unused();let h=|d:nat|f(first::words(d));
    power(64,32);power(96,32);
    assert(k::space(1)==u*w*w);
    let axis=|i:nat|finite::sum(w,|j:nat|h(i*w+j));
    split(u*w,w,h);
    split(u,w,axis);
    let rows=|s:nat|finite::sum(w,|i:nat|axis(s*w+i));
    assert forall|s:nat|s<u implies #[trigger] rows(s)==separate(f) by {
        let source=|i:nat|axis(s*w+i);
        let target=|i:nat|finite::sum(w,|j:nat|f((finite::bytes(i,32),finite::bytes(j,32))));
        assert forall|i:nat|i<w implies #[trigger] source(i)==target(i) by {
            let a=|j:nat|h((s*w+i)*w+j);let b=|j:nat|f((finite::bytes(i,32),finite::bytes(j,32)));
            assert forall|j:nat|j<w implies #[trigger] a(j)==b(j) by {coordinates(s,i,j);}
            first::equal(w,a,b);
        }
        first::equal(w,source,target);
    }
    first::equal(u,rows,|_:nat|separate(f));constant(u,separate(f));
    assert(finite::sum(u*w,axis)==finite::sum(u,rows));
}
pub open spec fn weighted(p:crate::probability::Population,v:first::Vote,i:nat,u:nat)->F {
    |pair:k::Pair|if v(i,p.setup(u).public().names,pair){(p.weight)(i)}else{0}
}
pub open spec fn draw(p:crate::probability::Population,v:first::Vote,i:nat,u:nat,is_real:bool)->nat {
    let f=weighted(p,v,i,u);if is_real {f(first::honest(p,u))}else{separate(f)}
}
pub open spec fn by_key(p:crate::probability::Population,v:first::Vote,i:nat,is_real:bool)->nat {
    finite::sum(p.samples*p.samples,|u:nat|draw(p,v,i,u,is_real))
}
pub open spec fn direct(p:crate::probability::Population,v:first::Vote,is_real:bool)->nat {
    finite::sum(p.contexts,|i:nat|by_key(p,v,i,is_real))
}
proof fn factor(n:nat,c:nat,f:spec_fn(nat)->nat)
    ensures finite::sum(n,|i:nat|c*f(i))==c*finite::sum(n,f),decreases n,
{
    if n>0 {
        let p=(n-1) as nat;factor(p,c,f);
        assert(finite::sum(n,f)==finite::sum(p,f)+f(p));
        assert(c*(finite::sum(p,f)+f(p))==c*finite::sum(p,f)+c*f(p)) by(nonlinear_arith);
    }else{assert(c*0nat==0) by(nonlinear_arith);}
}
pub proof fn law(p:crate::probability::Population,v:first::Vote,is_real:bool)
    ensures first::count(p,v,is_real)==(if is_real{k::space(1)}else{unused()})*direct(p,v,is_real)
{
    let c=if is_real{k::space(1)}else{unused()};
    let a=|i:nat|first::by_key(p,v,is_real,i);let b=|i:nat|by_key(p,v,i,is_real);
    assert forall|i:nat|i<p.contexts implies #[trigger] a(i)==c*b(i) by {
        let src=|u:nat|finite::sum(k::space(1),|d:nat|first::mark(p,v,is_real,i,u,d));
        let dst=|u:nat|draw(p,v,i,u,is_real);
        assert forall|u:nat|u<p.samples*p.samples implies #[trigger] src(u)==c*dst(u) by {
            let f=weighted(p,v,i,u);
            if is_real {
                constant(k::space(1),f(first::honest(p,u)));
                assert((|d:nat|first::mark(p,v,is_real,i,u,d)) =~= (|_:nat|f(first::honest(p,u))));
            }else{
                grid(f);assert((|d:nat|first::mark(p,v,is_real,i,u,d)) =~= (|d:nat|f(first::words(d))));
            }
        }
        first::equal(p.samples*p.samples,src,|u:nat|c*dst(u));factor(p.samples*p.samples,c,dst);
    }
    first::equal(p.contexts,a,|i:nat|c*b(i));factor(p.contexts,c,b);
}

pub proof fn finite_bound(base:crate::probability::Population,v:first::Vote)
    requires first::experiment(base,v).represented(),
    ensures ({
        let p=first::experiment(base,v);
        k::gap(k::space(1)*direct(p,v,true),unused()*direct(p,v,false))<=
            p.residual()+k::gap(p.votes(k::Game::ExpandReal(0)),p.votes(k::Game::ExpandRF(0)))
    }),
{
    let p=first::experiment(base,v);
    law(p,v,true);law(p,v,false);first::reduction(base,v);
}

}
