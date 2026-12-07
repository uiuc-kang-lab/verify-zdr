//! One empty-input NK split, with separate coordinates for both traffic directions.
use crate::{finite as f,noise,reduction as h};
use vstd::prelude::*;
verus! {
pub type Vote=spec_fn(h::Pair)->bool;
pub open spec fn width()->nat {f::power(256,32)}
pub open spec fn word(i:nat)->h::Bytes {f::bytes(i,32)}
pub open spec fn detect(v:Vote,p:h::Pair)->nat {if v(p){1}else{0}}
pub open spec fn product(v:Vote)->nat {
    f::sum(width(),|i:nat|f::sum(width(),|j:nat|detect(v,(word(i),word(j)))))
}
pub open spec fn derive(mac:h::Hmac,ck:h::Bytes)->h::Pair {
    h::expand(h::keyed(mac,mac(ck,Seq::empty())))
}
pub open spec fn real(mac:h::Hmac,v:Vote)->nat {
    f::sum(width(),|i:nat|detect(v,derive(mac,word(i))))
}
pub open spec fn ask()->h::Choose {|_:nat| |_:h::History|Some(Seq::<u8>::empty())}
pub open spec fn test(v:Vote)->h::Test {|_:nat,h:h::History|h.len()==1 && v(h[0].1)}
pub open spec fn tally(mac:h::Hmac,v:Vote,g:h::Game)->nat {h::votes(1,mac,ask(),test(v),1,g)}
pub open spec fn extract_gap(mac:h::Hmac,v:Vote)->nat {
    h::gap(tally(mac,v,h::Game::ExtractReal),tally(mac,v,h::Game::ExtractRF))
}
pub open spec fn expand_gap(mac:h::Hmac,v:Vote)->nat {
    h::gap(tally(mac,v,h::Game::ExpandReal(0)),tally(mac,v,h::Game::ExpandRF(0)))
}
pub fn source<P:noise::Primitives>(p:&mut P,s:noise::Symmetric<P::Secret>,initiator:bool)->(keys:noise::Keys<P::Secret>)
    ensures ({
        let pair=derive(|k:h::Bytes,x:h::Bytes|noise::hmac_model::<P>(k,x),s.chaining());
        &&& (keys.sending(),keys.receiving())==if initiator{pair}else{(pair.1,pair.0)}
    }),
{
    let keys=noise::split(p,s,initiator);
    proof {h::source::<P>(s.chaining(),Seq::empty());}
    keys
}
pub proof fn rank_cat(a:h::Bytes,b:h::Bytes)
    ensures f::rank(a+b)==f::rank(a)*f::power(256,b.len())+f::rank(b),
    decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);assert(f::rank(b)==0 && f::power(256,b.len())==1);
        assert(f::rank(a)*1==f::rank(a)) by(nonlinear_arith); } else {
        let before=b.drop_last();rank_cat(a,before);
        assert((a+b).drop_last() =~= a+before);
        assert((a+b).last()==b.last());
        assert(f::rank(a+b)==256*f::rank(a+before)+b.last() as nat);
        assert(f::rank(b)==256*f::rank(before)+b.last() as nat);
        assert(f::power(256,b.len())==256*f::power(256,before.len()));
        assert(256*(f::rank(a)*f::power(256,before.len())+f::rank(before))+b.last() as nat
            ==f::rank(a)*(256*f::power(256,before.len()))+(256*f::rank(before)+b.last() as nat)) by(nonlinear_arith);
        assert(f::rank(a+b)==f::rank(a)*f::power(256,b.len())+f::rank(b)) by(nonlinear_arith)
            requires f::rank(a+b)==256*f::rank(a+before)+b.last() as nat,
                f::rank(a+before)==f::rank(a)*f::power(256,before.len())+f::rank(before),
                f::rank(b)==256*f::rank(before)+b.last() as nat,
                f::power(256,b.len())==256*f::power(256,before.len());
    }
}
pub open spec fn tag(i:nat,j:nat,k:nat,l:nat)->nat {((i*width()+j)*width()+k)*width()+l}
pub proof fn decode(i:nat,j:nat,k:nat,l:nat)
    requires i<width(),j<width(),k<width(),l<width(),
    ensures ({
        let d=h::deck(1,tag(i,j,k,l));
        &&& h::word(d,0)==word(i) && h::salt(d,0)==word(j) && h::pair(d,0)==(word(k),word(l))
        &&& h::one()!=word(k).push(2u8) && h::expand(h::ideal_challenge(h::pair(d,0)))==(word(k),word(l))
    }),
{
    let a=word(i);let b=word(j);let c=word(k);let z=word(l);
    f::rank_roundtrip(i,32);f::rank_roundtrip(j,32);f::rank_roundtrip(k,32);f::rank_roundtrip(l,32);
    rank_cat(a,b);rank_cat(a+b,c);rank_cat(a+b+c,z);
    let d=a+b+c+z;
    f::byte_roundtrip(d);
    assert(f::rank(d)==tag(i,j,k,l));
    assert(d==h::deck(1,tag(i,j,k,l)));
    assert(h::word(d,0) =~= a);assert(h::word(d,1) =~= b);
    assert(h::word(d,2) =~= c);assert(h::word(d,3) =~= z);
    h::two_distinct((c,z));
}

pub proof fn ext(n:nat,x:spec_fn(nat)->nat,y:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] x(i)==y(i),
    ensures f::sum(n,x)==f::sum(n,y),decreases n,
{if n>0 {ext((n-1) as nat,x,y);assert(x((n-1) as nat)==y((n-1) as nat));}}
proof fn window(start:nat,n:nat,x:spec_fn(nat)->nat)
    ensures f::sum(start+n,x)==f::sum(start,x)+f::sum(n,|i:nat|x(start+i)),decreases n,
{if n>0 {window(start,(n-1) as nat,x);}}
pub proof fn grid(rows:nat,cols:nat,x:spec_fn(nat)->nat)
    ensures f::sum(rows*cols,x)==f::sum(rows,|i:nat|f::sum(cols,|j:nat|x(i*cols+j))),
    decreases rows,
{
    if rows>0 {
        let p=(rows-1) as nat;grid(p,cols,x);
        window(p*cols,cols,x);
        assert(rows*cols==p*cols+cols) by(nonlinear_arith) requires rows==p+1;
    } else {assert(rows*cols==0) by(nonlinear_arith) requires rows==0;}
}
pub proof fn constant(n:nat,c:nat)
    ensures f::sum(n,|_:nat|c)==n*c,decreases n,
{if n>0 {let p=(n-1) as nat;constant(p,c);assert(n*c==p*c+c) by(nonlinear_arith) requires n==p+1;} else {assert(n*c==0) by(nonlinear_arith) requires n==0;}}
pub proof fn scale(n:nat,c:nat,x:spec_fn(nat)->nat)
    ensures f::sum(n,|i:nat|c*x(i))==c*f::sum(n,x),decreases n,
{if n>0 {let p=(n-1) as nat;scale(p,c,x);
    assert(c*(f::sum(p,x)+x(p))==c*f::sum(p,x)+c*x(p)) by(nonlinear_arith);
    assert(c*f::sum(n,x)==c*f::sum(p,x)+c*x(p)) by(nonlinear_arith) requires f::sum(n,x)==f::sum(p,x)+x(p);
} else {assert(c*f::sum(n,x)==0) by(nonlinear_arith) requires f::sum(n,x)==0;} }
pub proof fn word_mass()
    ensures width()>0,h::space(1)==width()*width()*width()*width(),
{assert(f::power(256,128)==f::power(256,32)*f::power(256,32)*f::power(256,32)*f::power(256,32)) by(compute);f::challenge_space();}

pub open spec fn inner(v:Vote,mac:h::Hmac,g:h::Game)->spec_fn(nat)->nat{
    |x:nat| h::mark(1,mac,ask(),test(v),g,0,x)
}
pub proof fn point(mac:h::Hmac,v:Vote,i:nat,j:nat,k:nat,l:nat)
    requires i<width(),j<width(),k<width(),l<width(),
    ensures inner(v,mac,h::Game::Ideal)(tag(i,j,k,l))==detect(v,(word(k),word(l))),
        inner(v,mac,h::Game::Real)(tag(i,j,k,l))==detect(v,derive(mac,word(i))),
{
    decode(i,j,k,l);reveal_with_fuel(h::run,2);
    let d=h::deck(1,tag(i,j,k,l));
    let x=Seq::<u8>::empty();
    assert(h::view(mac,d,h::Game::Real,ask()(0),1) =~= seq![(x,derive(mac,word(i)))]);
    assert(h::view(mac,d,h::Game::Ideal,ask()(0),1) =~= seq![(x,(word(k),word(l)))]);
}
}

verus! {
pub type Four=spec_fn(nat,nat,nat,nat)->nat;
pub open spec fn each4(g:Four)->nat {
    let n=width();
    f::sum(n,|i:nat| f::sum(n,|j:nat| f::sum(n,|k:nat| f::sum(n,|l:nat|g(i,j,k,l)))))
}
pub proof fn flatten(x:spec_fn(nat)->nat,g:Four)
    requires forall|i:nat,j:nat,k:nat,l:nat| i<width() && j<width() && k<width() && l<width()
        ==> x(tag(i,j,k,l))==#[trigger] g(i,j,k,l),
    ensures f::sum(h::space(1),x)==each4(g),
{
    word_mass();let n=width();
    let u=|a:nat|f::sum(n,|b:nat|x(a*n+b));
    let v=|a:nat|f::sum(n,|b:nat|u(a*n+b));
    let w=|a:nat|f::sum(n,|b:nat|v(a*n+b));
    grid(n*n*n,n,x);grid(n*n,n,u);grid(n,n,v);
    let left=w;
    let right=|i:nat|f::sum(n,|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l))));
    assert forall|i:nat|i<n implies #[trigger] left(i)==right(i) by {
        let l2=|j:nat|v(i*n+j);
        let r2=|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l)));
        assert forall|j:nat|j<n implies #[trigger] l2(j)==r2(j) by {
            let l3=|k:nat|u((i*n+j)*n+k);let r3=|k:nat|f::sum(n,|l:nat|g(i,j,k,l));
            assert forall|k:nat|k<n implies #[trigger] l3(k)==r3(k) by {
                let l4=|l:nat|x(tag(i,j,k,l));let r4=|l:nat|g(i,j,k,l);
                assert((|l:nat|x(((i*n+j)*n+k)*n+l)) =~= l4);
                ext(n,l4,r4);
                assert(l3(k)==f::sum(n,l4));
                assert(r3(k)==f::sum(n,r4));
            }
            ext(n,l3,r3);
        }
        ext(n,l2,r2);
    }
    ext(n,left,right);
    assert(f::sum(h::space(1),x)==f::sum(n,w));
    assert(each4(g)==f::sum(n,right));
}
proof fn const_fn(n:nat,x:spec_fn(nat)->nat,c:nat)
    requires forall|i:nat|i<n ==> #[trigger] x(i)==c,
    ensures f::sum(n,x)==n*c,
{ext(n,x,|_:nat|c);constant(n,c);}
proof fn ideal_rows(v:Vote,g:Four)
    requires forall|i:nat,j:nat,k:nat,l:nat|#[trigger] g(i,j,k,l)==detect(v,(word(k),word(l))),
    ensures each4(g)==width()*width()*product(v),
{
    let n=width();let val=product(v);
    let row=|i:nat| f::sum(n,|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l))));
    assert forall|i:nat|i<n implies #[trigger] row(i)==n*val by {
        let col=|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l)));
        assert forall|j:nat| j<n implies #[trigger] col(j)==val by {
            let x=|k:nat|f::sum(n,|l:nat|g(i,j,k,l));
            let y=|k:nat|f::sum(n,|l:nat|detect(v,(word(k),word(l))));
            assert forall|k:nat| k<n implies #[trigger] x(k)==y(k) by {
                ext(n,|l:nat|g(i,j,k,l),|l:nat|detect(v,(word(k),word(l))));
            }
            ext(n,x,y);
        }
        const_fn(n,col,val);
    }
    const_fn(n,row,n*val);
    assert(n*(n*val)==(n*n)*val) by(nonlinear_arith);
}
proof fn real_rows(g:Four,honest:spec_fn(nat)->nat)
    requires forall|i:nat,j:nat,k:nat,l:nat|#[trigger] g(i,j,k,l)==honest(i),
    ensures each4(g)==width()*width()*width()*f::sum(width(),honest),
{
    let n=width();let row=|i:nat|f::sum(n,|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l))));
    let scaled=|i:nat|n*n*n*honest(i);
    assert forall|i:nat| i<n implies #[trigger] row(i)==scaled(i) by {
        let c=honest(i);
        let col=|j:nat|f::sum(n,|k:nat|f::sum(n,|l:nat|g(i,j,k,l)));
        assert forall|j:nat|j<n implies #[trigger] col(j)==n*(n*c) by {
            let step=|k:nat|f::sum(n,|l:nat|g(i,j,k,l));
            assert forall|k:nat|k<n implies #[trigger] step(k)==n*c by {
                const_fn(n,|l:nat|g(i,j,k,l),c);
            }
            const_fn(n,step,n*c);
        }
        const_fn(n,col,n*(n*c));
        assert(n*(n*(n*c))==n*n*n*c) by(nonlinear_arith);
    }
    ext(n,row,scaled);scale(n,n*n*n,honest);
}
pub proof fn counts(mac:h::Hmac,v:Vote)
    ensures tally(mac,v,h::Game::Real)==width()*width()*width()*real(mac,v),
        tally(mac,v,h::Game::Ideal)==width()*width()*product(v),
{
    let n=width();
    let honest=|i:nat|detect(v,derive(mac,word(i)));
    let rg=|i:nat,_j:nat,_k:nat,_l:nat|honest(i);
    let ig=|_i:nat,_j:nat,k:nat,l:nat|detect(v,(word(k),word(l)));
    let x=inner(v,mac,h::Game::Real);let y=inner(v,mac,h::Game::Ideal);
    assert forall|i:nat,j:nat,k:nat,l:nat|i<n && j<n && k<n && l<n implies
        x(tag(i,j,k,l))==#[trigger] rg(i,j,k,l)
        by {point(mac,v,i,j,k,l);}
    assert forall|i:nat,j:nat,k:nat,l:nat|i<n && j<n && k<n && l<n implies
        y(tag(i,j,k,l))==#[trigger] ig(i,j,k,l)
        by {point(mac,v,i,j,k,l);}
    flatten(x,rg);flatten(y,ig);
    ideal_rows(v,ig);real_rows(rg,honest);
    reveal_with_fuel(f::sum,2);
}
pub proof fn bound(mac:h::Hmac,v:Vote)
    ensures h::gap(width()*width()*width()*real(mac,v),width()*width()*product(v))
        <=extract_gap(mac,v)+expand_gap(mac,v),
{
    counts(mac,v);h::complete(1,mac,ask(),test(v),1);
    reveal_with_fuel(f::sum,2);
}
}
