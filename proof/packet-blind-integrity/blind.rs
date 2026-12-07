use vstd::prelude::*;

verus! {

// An arbitrary number of observable unsuccessful replies can precede a stop.
// The callback holds the observer's independent tape and all public state.
// None is early stop. A malformed candidate has tag None and receives rejection.
pub struct Candidate {
    pub nonce: nat,
    pub text: Seq<u8>,
    pub ad: Seq<u8>,
    pub tag: Option<nat>,
}
pub type Observer = spec_fn(Seq<bool>) -> Option<Candidate>;
pub type Offset = spec_fn(Candidate) -> nat;
pub type Count = spec_fn(Seq<nat>) -> nat;

pub open spec fn accepts(m: nat, pads: Seq<nat>, h: Offset, c: Candidate) -> bool {
    c.nonce < pads.len() && c.tag.is_some() &&
    c.tag.unwrap() == (h(c) + pads[c.nonce as int]) % m
}

// Any behavior after the first acceptance is allowed by after. The rejecting
// game sees the same history until then. terminal includes the observer's vote.
pub open spec fn play(m: nat, pads: Seq<nat>, h: Offset, observer: Observer,
    history: Seq<bool>, q: nat, after: spec_fn(Seq<nat>,Seq<bool>,Candidate)->bool,
    terminal: spec_fn(Seq<bool>)->bool, check_tag: bool) -> bool decreases q {
    if q == 0 || observer(history).is_none() { terminal(history) }
    else {
        let c = observer(history).unwrap();
        if check_tag && accepts(m,pads,h,c) { after(pads,history,c) }
        else { play(m,pads,h,observer,history.push(false),(q-1) as nat,after,terminal,check_tag) }
    }
}

pub open spec fn changed(m: nat, h: Offset, observer: Observer, history: Seq<bool>,
    q: nat, after: spec_fn(Seq<nat>,Seq<bool>,Candidate)->bool, terminal: spec_fn(Seq<bool>)->bool) -> Count {
    |pads:Seq<nat>| if play(m,pads,h,observer,history,q,after,terminal,true)
        != play(m,pads,h,observer,history,q,after,terminal,false) { 1 } else { 0 }
}

pub open spec fn sum(n: nat, f: spec_fn(nat)->nat) -> nat decreases n {
    if n==0 { 0 } else { sum((n-1) as nat,f) + f((n-1) as nat) }
}

pub proof fn sum_const(n: nat, f: spec_fn(nat)->nat, k: nat)
    requires forall|i:nat| i<n ==> #[trigger] f(i)==k,
    ensures sum(n,f)==n*k, decreases n {
    reveal_with_fuel(sum,2);
    if n>0 { sum_const((n-1) as nat,f,k);
        assert(f((n-1) as nat)==k);
        assert(n*k==((n-1) as nat)*k+k) by(nonlinear_arith) requires n==((n-1) as nat)+1; } else { assert(n*k==0) by(nonlinear_arith) requires n==0; }
}

pub proof fn sum_bound(n: nat, f:spec_fn(nat)->nat, g:spec_fn(nat)->nat, j:spec_fn(nat)->nat)
    requires forall|i:nat| i<n ==> #[trigger] f(i)<=g(i)+j(i),
    ensures sum(n,f)<=sum(n,g)+sum(n,j), decreases n {
    if n>0 { sum_bound((n-1) as nat,f,g,j); }
}

// Enumerate each ordered table of n independent uniform pads exactly once,
// retaining a prefix p to expose the selected coordinate.
pub open spec fn branches(m:nat,n:nat,p:Seq<nat>,f:Count,width:nat)->nat decreases n,width {
    if n==0 { f(p) } else if width==0 { 0 } else {
        branches(m,n,p,f,(width-1) as nat)+branches(m,(n-1) as nat,p.push((width-1) as nat),f,m)
    }
}

pub open spec fn mass(m:nat,n:nat,p:Seq<nat>,f:Count)->nat { branches(m,n,p,f,m) }

pub proof fn disjoint(m:nat,n:nat,p:Seq<nat>,f:Count,width:nat,g:spec_fn(nat)->nat)
    requires n>0,forall|i:nat| i<width ==> #[trigger] g(i)==mass(m,(n-1) as nat,p.push(i),f),
    ensures branches(m,n,p,f,width)==sum(width,g), decreases width {
    if width>0 { disjoint(m,n,p,f,(width-1) as nat,g); assert(g((width-1) as nat)==mass(m,(n-1) as nat,p.push((width-1) as nat),f)); }
}

pub open spec fn size(m:nat,n:nat)->nat decreases n {
    if n==0 { 1 } else { m*size(m,(n-1) as nat) }
}

pub proof fn constant_mass(m:nat,n:nat,p:Seq<nat>,f:Count,k:nat)
    requires forall|s:Seq<nat>| s.len()==p.len()+n && s.take(p.len() as int)==p ==> #[trigger] f(s)==k,
    ensures mass(m,n,p,f)==size(m,n)*k, decreases n {

    if n==0 { assert(p.take(p.len() as int)==p); assert(f(p)==k); assert(size(m,n)==1); assert(mass(m,n,p,f)==f(p)); assert(size(m,n)*k==k) by(nonlinear_arith) requires size(m,n)==1; }
    else {
        let g=|i:nat|mass(m,(n-1) as nat,p.push(i),f);
        assert forall|i:nat| i<m implies #[trigger] g(i)==size(m,(n-1) as nat)*k by {
            assert forall|s:Seq<nat>| s.len()==p.len()+n && s.take(p.len() as int+1)==p.push(i)
                implies #[trigger] f(s)==k by {
                assert(s.take(p.len() as int)==p) by {
                    assert(s.take(p.len() as int+1).take(p.len() as int)=~=p);
                }
            }
            constant_mass(m,(n-1) as nat,p.push(i),f,k);
        }
        sum_const(m,g,size(m,(n-1) as nat)*k);
        disjoint(m,n,p,f,m,g);
        assert(size(m,n)==m*size(m,(n-1) as nat));
        assert(m*(size(m,(n-1) as nat)*k)==(m*size(m,(n-1) as nat))*k) by(nonlinear_arith); assert(mass(m,n,p,f)==size(m,n)*k);
    }
}

pub proof fn subadditive(m:nat,n:nat,p:Seq<nat>,f:Count,g:Count,j:Count)
    requires forall|s:Seq<nat>| #[trigger] f(s)<=g(s)+j(s),
    ensures mass(m,n,p,f)<=mass(m,n,p,g)+mass(m,n,p,j), decreases n {

    if n>0 {
        let a=|i:nat|mass(m,(n-1) as nat,p.push(i),f);
        let b=|i:nat|mass(m,(n-1) as nat,p.push(i),g);
        let c=|i:nat|mass(m,(n-1) as nat,p.push(i),j);
        assert forall|i:nat| i<m implies #[trigger] a(i)<=b(i)+c(i) by {
            subadditive(m,(n-1) as nat,p.push(i),f,g,j);
        }
        sum_bound(m,a,b,c);
        disjoint(m,n,p,f,m,a);
        disjoint(m,n,p,g,m,b);
        disjoint(m,n,p,j,m,c);
    } else { assert(f(p)<=g(p)+j(p)); }
}

// For a fixed public candidate and fixed first halves of block zero, the
// modular translation has at most one preimage among full-width pads.
pub proof fn unique(m:nat,a:nat,i:nat,j:nat)
    requires m>0,i<m,j<m,(a+i)%m==(a+j)%m,
    ensures i==j {
    vstd::arithmetic::div_mod::lemma_sub_mod_noop((a+i) as int,a as int,m as int);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop((a+j) as int,a as int,m as int);
    vstd::arithmetic::div_mod::lemma_small_mod(i,m);
    vstd::arithmetic::div_mod::lemma_small_mod(j,m);
}

pub proof fn sparse(n:nat,f:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat| i<n ==> #[trigger] f(i)<=k,
        forall|i:nat,j:nat| i<n && j<n && #[trigger] f(i)>0 && #[trigger] f(j)>0 ==> i==j,
    ensures sum(n,f)<=k, decreases n {
    if n>0 {
        let last=(n-1) as nat;
        if f(last)>0 { sum_const(last,f,0); }
        else { sparse(last,f,k); }
    }
}

pub open spec fn single(m:nat,h:Offset,c:Candidate)->Count {
    |s:Seq<nat>| if accepts(m,s,h,c) { 1 } else { 0 }
}

pub proof fn coordinate(m:nat,n:nat,p:Seq<nat>,h:Offset,c:Candidate)
    requires m>0,p.len()<=c.nonce,
    ensures m*mass(m,n,p,single(m,h,c))<=size(m,n), decreases n {

    let f=single(m,h,c);
    if n==0 { assert(!accepts(m,p,h,c)); assert(mass(m,n,p,f)==0); assert(m*mass(m,n,p,f)==0) by(nonlinear_arith) requires mass(m,n,p,f)==0; }
    else {
        let tail=(n-1) as nat;
        let k=size(m,tail);
        let g=|i:nat|mass(m,tail,p.push(i),f);
        disjoint(m,n,p,f,m,g);
        assert(size(m,n)==m*k);
        if c.nonce==p.len() {
            assert forall|i:nat| i<m implies #[trigger] g(i)==
                (if c.tag.is_some() && c.tag.unwrap()==(h(c)+i)%m { k } else { 0 }) by {
                let x:nat=if c.tag.is_some() && c.tag.unwrap()==(h(c)+i)%m { 1 } else { 0 };
                assert forall|s:Seq<nat>| s.len()==p.len()+n && s.take(p.len() as int+1)==p.push(i)
                    implies #[trigger] f(s)==x by {
                    assert(s.take(p.len() as int+1)[p.len() as int]==s[p.len() as int]);
                }
                constant_mass(m,tail,p.push(i),f,x);
            }
            assert forall|i:nat,j:nat| i<m && j<m && #[trigger] g(i)>0 && #[trigger] g(j)>0 implies i==j by {
                unique(m,h(c),i,j);
            }
            sparse(m,g,k);
            assert(m*sum(m,g)<=m*k) by(nonlinear_arith) requires sum(m,g)<=k; assert(m*mass(m,n,p,f)<=size(m,n));
        } else {
            assert forall|i:nat| i<m implies m*#[trigger] g(i)<=k by { coordinate(m,tail,p.push(i),h,c); }
            scale_sum(m,m,g,k); assert(m*mass(m,n,p,f)<=size(m,n));
        }
    }
}

pub proof fn scale_sum(n:nat,m:nat,f:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat| i<n ==> m*#[trigger] f(i)<=k,
    ensures m*sum(n,f)<=n*k, decreases n {
    if n>0 {
        let j=(n-1) as nat; scale_sum(j,m,f,k); assert(m*f(j)<=k);
        assert(m*sum(n,f)==m*sum(j,f)+m*f(j)) by(nonlinear_arith) requires sum(n,f)==sum(j,f)+f(j);
        assert(n*k==j*k+k) by(nonlinear_arith) requires n==j+1;
    } else { assert(m*sum(n,f)==0 && n*k==0) by(nonlinear_arith) requires n==0,sum(n,f)==0; }
}

pub proof fn blind_bound(m:nat,n:nat,h:Offset,observer:Observer,history:Seq<bool>,q:nat,
    after:spec_fn(Seq<nat>,Seq<bool>,Candidate)->bool,terminal:spec_fn(Seq<bool>)->bool)
    requires m>0,
    ensures m*mass(m,n,Seq::empty(),changed(m,h,observer,history,q,after,terminal))<=q*size(m,n),
        mass(m,n,Seq::empty(),changed(m,h,observer,history,q,after,terminal))<=size(m,n),
    decreases q {
    let p=Seq::<nat>::empty();
    let f=changed(m,h,observer,history,q,after,terminal);
    let one:Count=|_:Seq<nat>|1nat;
    let zero:Count=|_:Seq<nat>|0nat;
    constant_mass(m,n,p,one,1); constant_mass(m,n,p,zero,0);
    subadditive(m,n,p,f,one,zero);
    if q==0 || observer(history).is_none() {
        constant_mass(m,n,p,f,0); assert(m*mass(m,n,p,f)==0) by(nonlinear_arith) requires mass(m,n,p,f)==0;
    } else {
        let c=observer(history).unwrap();
        let j=(q-1) as nat;
        let tail=changed(m,h,observer,history.push(false),j,after,terminal);
        let hit=single(m,h,c);
        assert forall|s:Seq<nat>| #[trigger] f(s)<=hit(s)+tail(s) by {}
        subadditive(m,n,p,f,hit,tail);
        coordinate(m,n,p,h,c);
        blind_bound(m,n,h,observer,history.push(false),j,after,terminal);
        assert(m*mass(m,n,p,f)<=q*size(m,n)) by(nonlinear_arith)
            requires mass(m,n,p,f)<=mass(m,n,p,hit)+mass(m,n,p,tail),
                m*mass(m,n,p,hit)<=size(m,n), m*mass(m,n,p,tail)<=j*size(m,n), q==j+1;
    }
}

} // verus!
