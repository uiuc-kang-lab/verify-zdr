use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod,lemma_fundamental_div_mod_converse};
use crate::blind::size;
verus! {
pub open spec fn digit(m:nat,t:nat,i:nat)->nat decreases i {
    if i==0 { t%m } else { digit(m,t/m,(i-1) as nat) }
}
pub open spec fn decode(m:nat,t:nat,n:nat)->Seq<nat> {
    Seq::new(n,|i:int|digit(m,t,i as nat))
}
pub open spec fn encode(m:nat,s:Seq<nat>)->nat decreases s.len() {
    if s.len()==0 {0} else {s.first()+m*encode(m,s.skip(1))}
}
pub open spec fn fits(m:nat,s:Seq<nat>)->bool {
    forall|i:int| 0<=i<s.len() ==> #[trigger] s[i]<m
}
pub proof fn left(m:nat,s:Seq<nat>)
    requires m>0,fits(m,s),
    ensures encode(m,s)<size(m,s.len()),decode(m,encode(m,s),s.len())==s,
    decreases s.len() {
    if s.len()==0 {assert(decode(m,0,0)=~=s);} else {
        let sub=s.skip(1);let v=encode(m,sub);let x=encode(m,s);
        assert(fits(m,sub)) by { assert forall|i:int| 0<=i<sub.len() implies #[trigger] sub[i]<m by {assert(sub[i]==s[i+1]);} }
        left(m,sub);assert(s.first()<m);
        lemma_fundamental_div_mod_converse(x as int,m as int,v as int,s.first() as int);
        assert(x<m*size(m,sub.len())) by(nonlinear_arith) requires x==s.first()+m*v,s.first()<m,v<size(m,sub.len());
        assert(decode(m,x,s.len())=~=s) by {
            assert forall|i:int| 0<=i<s.len() implies decode(m,x,s.len())[i]==s[i] by {
                if i>0 {assert(digit(m,x,i as nat)==decode(m,v,sub.len())[i-1]);}
            }
        }
    }
}
pub proof fn right(m:nat,t:nat,n:nat)
    requires m>0,t<size(m,n),
    ensures fits(m,decode(m,t,n)),encode(m,decode(m,t,n))==t, decreases n {
    let s=decode(m,t,n);
    if n==0 {assert(s.len()==0);} else {
        let tail=(n-1) as nat;
        lemma_fundamental_div_mod(t as int,m as int);
        assert(t/m<size(m,tail)) by(nonlinear_arith)
            requires t<m*size(m,tail),t==m*(t/m)+t%m,m>0;
        right(m,t/m,tail);
        assert(s.skip(1)=~=decode(m,t/m,tail));
        assert(fits(m,s)) by {
            assert forall|i:int| 0<=i<s.len() implies #[trigger] s[i]<m by {
                if i>0 { assert(s.skip(1)[i-1]==s[i]); }
            }
        }
    }
}
}
