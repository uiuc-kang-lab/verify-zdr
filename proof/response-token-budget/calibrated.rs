//! Compile a public body-length histogram into a total single-word policy.
use crate::{singleton::Support,weighted::{self,Policy,WORDS}};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_div_is_ordered,lemma_fundamental_div_mod};
use vstd::prelude::*;

verus! {

pub open spec fn prefix(counts:Seq<u32>,n:nat)->nat
    recommends n<=counts.len(),
    decreases n,
{
    if n==0 {0} else {prefix(counts,(n-1) as nat)+counts[n-1] as nat}
}

pub open spec fn boundary(counts:Seq<u32>,i:nat)->nat
    recommends i<=counts.len(),prefix(counts,counts.len())>0,
{
    (65536*prefix(counts,i))/prefix(counts,counts.len())
}

pub open spec fn slots(counts:Seq<u32>,i:nat)->nat
    recommends i<counts.len(),prefix(counts,counts.len())>0,
{
    (boundary(counts,i+1)-boundary(counts,i)) as nat
}

proof fn monotone(c:Seq<u32>,i:nat,j:nat)
    requires i<=j<=c.len(),
    ensures prefix(c,i)<=prefix(c,j),
    decreases j-i,
{ if i<j {monotone(c,i,(j-1) as nat);} }

proof fn rounding_identity(m:int,a:int,b:int,lo:int,hi:int,d:int)
    requires m*b+hi==m*a+lo+d,
    ensures (b-a)*m+hi==d+lo,
{ assert((b-a)*m+hi==d+lo) by(nonlinear_arith) requires m*b+hi==m*a+lo+d; }

pub proof fn accuracy(c:Seq<u32>,i:nat)
    requires i<c.len(),prefix(c,c.len())>0,
    ensures ({
        let m=prefix(c,c.len());let a=slots(c,i)*m;let b=65536*c[i as int] as nat;
        &&& a<b+m && b<a+m && (c[i as int]==0 ==> slots(c,i)==0)
    }),
{
    let m=prefix(c,c.len());
    let low=65536*prefix(c,i);let high=65536*prefix(c,i+1);
    let a=boundary(c,i);let b=boundary(c,i+1);
    lemma_div_is_ordered(low as int,high as int,m as int);
    lemma_fundamental_div_mod(low as int,m as int);
    lemma_fundamental_div_mod(high as int,m as int);
    assert(high==low+65536*c[i as int] as nat);
    assert(m*b+high%m==m*a+low%m+65536*c[i as int] as nat);
    rounding_identity(m as int,a as int,b as int,(low%m) as int,(high%m) as int,65536*c[i as int] as int);
    assert(slots(c,i)==b-a);
}

proof fn pushed(v:Seq<usize>,extra:usize,rank:usize)
    ensures weighted::occurrences(v.push(extra),rank,v.len()+1)==
        weighted::occurrences(v,rank,v.len())+(if extra==rank{1nat}else{0nat}),
{
    let f=v.push(extra);
    assert(f.last()==extra);
    same_prefix(v,f,rank,v.len());
}

proof fn same_prefix(a:Seq<usize>,b:Seq<usize>,r:usize,k:nat)
    requires k<=a.len(),k<=b.len(),forall|i:int|0<=i<k ==> #[trigger] a[i]==b[i],
    ensures weighted::occurrences(a,r,k)==weighted::occurrences(b,r,k),
    decreases k,
{ if k>0 {same_prefix(a,b,r,(k-1) as nat);} }

pub fn install<'a>(support:&'a Support,cap:u32,counts:&[u32])->(out:Option<Policy<'a>>)
    requires support.valid(),
    ensures out.is_some()==(cap<=61440 && counts.len()==support.eligible(cap)
            && prefix(counts@,counts.len() as nat)>0),
        out matches Some(p) ==> ({
            &&& p.support()==support && p.cap()==cap && p.tickets().len()==WORDS
            &&& forall|j:int| 0<=j<p.tickets().len() ==> #[trigger] p.tickets()[j]<counts.len()
            &&& forall|i:usize| i<counts.len() ==>
                #[trigger] weighted::occurrences(p.tickets(),i,WORDS as nat)==slots(counts@,i as nat)
        }),
{
    if cap>61440 || counts.len()!=support.count(cap) {return None;}
    proof {support.eligible_bounds(cap);}
    let mut total=0u64;
    let mut i=0usize;
    while i<counts.len()
        invariant i<=counts.len()<=145,total==prefix(counts@,i as nat),total<=i*4294967295,
        decreases counts.len()-i,
    {
        total+=counts[i] as u64;i+=1;
    }
    if total==0 {return None;}
    let mut tickets:Vec<usize>=Vec::with_capacity(WORDS);
    let mut cumulative=0u64;
    let mut rank=0usize;
    while rank<counts.len()
        invariant rank<=counts.len()<=145,counts.len()==support.eligible(cap),
            0<total==prefix(counts@,counts.len() as nat),total<=145*4294967295,
            cumulative==prefix(counts@,rank as nat),cumulative<=total,
            tickets.len()==boundary(counts@,rank as nat),tickets.len()<=WORDS,
            forall|j:int|0<=j<tickets.len() ==> #[trigger] tickets@[j]<rank,
            forall|j:usize|j<rank ==> #[trigger] weighted::occurrences(tickets@,j,tickets.len() as nat)==slots(counts@,j as nat),
        decreases counts.len()-rank,
    {
        let start=tickets.len();
        let ghost original=tickets@;
        proof {monotone(counts@,rank as nat+1,counts.len() as nat);}
        cumulative+=counts[rank] as u64;
        let end=(cumulative*(WORDS as u64)/total) as usize;
        proof {
            lemma_div_is_ordered(65536*prefix(counts@,rank as nat) as int,65536*cumulative as int,total as int);
            lemma_div_is_ordered(65536*cumulative as int,65536*total as int,total as int);
            assert(65536*total as int/total as int==65536) by(nonlinear_arith) requires total>0;
            assert(end==boundary(counts@,rank as nat+1));
            zero_other(original,rank,original.len());
        }
        while tickets.len()<end
            invariant start<=tickets.len()<=end<=WORDS, start==boundary(counts@,rank as nat),
                end==boundary(counts@,rank as nat+1),
                forall|j:int|0<=j<tickets.len() ==> #[trigger] tickets@[j]<=rank,
                weighted::occurrences(tickets@,rank,tickets.len() as nat)==tickets.len()-start,
                forall|j:usize|j<rank ==> #[trigger] weighted::occurrences(tickets@,j,tickets.len() as nat)==slots(counts@,j as nat),
            decreases end-tickets.len(),
        {
            let ghost before=tickets@;
            tickets.push(rank);
            proof {
                pushed(before,rank,rank);
                assert forall|j:usize|j<rank implies #[trigger] weighted::occurrences(tickets@,j,tickets.len() as nat)==slots(counts@,j as nat)
                    by {pushed(before,rank,j);}
            }
        }
        rank+=1;
    }
    proof {assert(65536*total as int/total as int==65536) by(nonlinear_arith) requires total>0;}
    Policy::install(support,cap,tickets)
}

proof fn zero_other(v:Seq<usize>,r:usize,n:nat)
    requires n<=v.len(),forall|i:int|0<=i<v.len() ==> #[trigger] v[i]<r,
    ensures weighted::occurrences(v,r,n)==0,
    decreases n,
{if n>0 {zero_other(v,r,(n-1) as nat);} }


/// Number of eligible ranks, reference observations, and selected words in a
/// declared event. The reference law is the supplied public histogram.
pub open spec fn event(c:Seq<u32>,keep:spec_fn(nat)->bool,k:nat)->(nat,nat,nat)
    recommends k<=c.len() && prefix(c,c.len())>0,
    decreases k,
{
    if k==0 {(0,0,0)} else {
        let j=(k-1) as nat;let (n,m,w)=event(c,keep,j);
        if keep(j) {(n+1,m+c[j as int] as nat,w+slots(c,j))}else{(n,m,w)}
    }
}

proof fn add_error(m:int,n:int,w:int,v:int,q:int,z:int)
    requires w*m<=65536*v+n*m,65536*v<=w*m+n*m,
        q*m<=65536*z+m,65536*z<=q*m+m,
    ensures (w+q)*m<=65536*(v+z)+(n+1)*m,65536*(v+z)<=(w+q)*m+(n+1)*m,
{
    assert((w+q)*m==w*m+q*m && (n+1)*m==n*m+m) by(nonlinear_arith);
}

proof fn piece(c:Seq<u32>,keep:spec_fn(nat)->bool,k:nat)
    requires k<=c.len(),prefix(c,c.len())>0,
    ensures ({
        let m=prefix(c,c.len());let (n,v,w)=event(c,keep,k);
        let (nn,vv,ww)=event(c,|i:nat|!keep(i),k);
        &&& n+nn==k && v+vv==prefix(c,k) && w+ww==boundary(c,k)
        &&& w*m<=65536*v+n*m && 65536*v<=w*m+n*m
    }),
    decreases k,
{
    let m=prefix(c,c.len());
    if k>0 {
        let j=(k-1) as nat;piece(c,keep,j);accuracy(c,j);
        let (n,v,w)=event(c,keep,j);
        lemma_div_is_ordered(65536*prefix(c,j) as int,65536*prefix(c,k) as int,m as int);
        if keep(j) {add_error(m as int,n as int,w as int,v as int,slots(c,j) as int,c[j as int] as int);}
    }
}

/// For any set of body ranks, dividing these inequalities by 65,536 times
/// the reference mass bounds the probability error by the smaller side's
/// number of ranks divided by 65,536.
pub proof fn event_bound(c:Seq<u32>,keep:spec_fn(nat)->bool)
    requires prefix(c,c.len())>0,
    ensures ({
        let m=prefix(c,c.len());let (n,v,w)=event(c,keep,c.len());
        let other=(c.len()-n) as nat;let k=if n<other{n}else{other};
        &&& w*m<=65536*v+k*m && 65536*v<=w*m+k*m
    }),
{
    let m=prefix(c,c.len());let invert=|i:nat|!keep(i);
    piece(c,keep,c.len());piece(c,invert,c.len());
    let (n,v,w)=event(c,keep,c.len());let (n2,v2,w2)=event(c,invert,c.len());
    assert(65536*m as int/m as int==65536) by(nonlinear_arith) requires m>0;
    assert((w+w2)*m==w*m+w2*m) by(nonlinear_arith);
    assert(w*m+w2*m==65536*m);
}

/// Connect the histogram bound to the actual word-by-word selector.
pub proof fn policy_counts(p:&Policy,c:Seq<u32>,i:usize)
    requires p.tickets().len()==WORDS, i<c.len(),prefix(c,c.len())>0,
        weighted::occurrences(p.tickets(),i,WORDS as nat)==slots(c,i as nat),
    ensures weighted::draws(p.tickets(),i,WORDS as nat)==slots(c,i as nat),
{
    weighted::cycles(p.tickets(),i,WORDS as nat);
    assert(65536nat/65536nat==1 && 65536nat%65536nat==0) by(compute);
}

/// Direct ballot on each supplied word, including ranks omitted by the table.
pub open spec fn words_for(t:Seq<usize>,keep:spec_fn(nat)->bool,end:nat)->nat
    recommends 0<t.len() && end<=65536,
    decreases end,
{
    if end==0 {0} else {
        let j=(end-1) as nat;
        words_for(t,keep,j)+if keep(t[(j%t.len()) as int] as nat){1nat}else{0nat}
    }
}

spec fn grouped(t:Seq<usize>,keep:spec_fn(nat)->bool,k:nat,end:nat)->nat
    recommends 0<t.len()<=65536,k<=145,end<=65536,
    decreases k,
{
    if k==0 {0} else {
        let i=(k-1) as nat;
        grouped(t,keep,i,end)+if keep(i){weighted::draws(t,i as usize,end)}else{0nat}
    }
}

proof fn one_more(t:Seq<usize>,keep:spec_fn(nat)->bool,k:nat,j:nat)
    requires 0<t.len()<=65536,k<=145,j<65536,
    ensures ({
        let actual=t[(j%t.len()) as int] as nat;
        grouped(t,keep,k,j+1)==grouped(t,keep,k,j)+if actual<k && keep(actual){1nat}else{0nat}
    }),
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;one_more(t,keep,i,j);
        assert(weighted::draws(t,i as usize,j+1)==weighted::draws(t,i as usize,j)
            +if t[(j%t.len()) as int]==i {1nat}else{0nat});
    }
}

proof fn grouped_zero(t:Seq<usize>,keep:spec_fn(nat)->bool,k:nat)
    requires 0<t.len()<=65536,k<=145,
    ensures grouped(t,keep,k,0)==0,
    decreases k,
{ if k>0 {grouped_zero(t,keep,(k-1) as nat);} }

proof fn count_words(t:Seq<usize>,keep:spec_fn(nat)->bool,k:nat,end:nat)
    requires 0<t.len()<=65536,k<=145,end<=65536,
        forall|j:int|0<=j<t.len() ==> #[trigger] t[j]<k,
    ensures grouped(t,keep,k,end)==words_for(t,keep,end),
    decreases end,
{
    if end>0 {
        let j=(end-1) as nat;count_words(t,keep,k,j);one_more(t,keep,k,j);
        assert(t[(j%t.len()) as int]<k);
    } else {grouped_zero(t,keep,k);}
}

proof fn group_profile(p:&Policy,c:Seq<u32>,keep:spec_fn(nat)->bool,k:nat)
    requires p.tickets().len()==WORDS,k<=c.len()<=145,prefix(c,c.len())>0,
        forall|i:usize|i<c.len() ==> #[trigger] weighted::occurrences(p.tickets(),i,WORDS as nat)==slots(c,i as nat),
    ensures grouped(p.tickets(),keep,k,65536)==event(c,keep,k).2,
    decreases k,
{
    if k>0 {
        let i=(k-1) as nat;group_profile(p,c,keep,i);policy_counts(p,c,i as usize);
    }
}

pub proof fn compiled_event(p:&Policy,c:Seq<u32>,keep:spec_fn(nat)->bool)
    requires p.tickets().len()==WORDS,c.len()<=145,prefix(c,c.len())>0,
        forall|j:int|0<=j<p.tickets().len() ==> #[trigger] p.tickets()[j]<c.len(),
        forall|i:usize|i<c.len() ==> #[trigger] weighted::occurrences(p.tickets(),i,WORDS as nat)==slots(c,i as nat),
    ensures ({
        let m=prefix(c,c.len());let (n,v,_)=event(c,keep,c.len());
        let other=(c.len()-n) as nat;let k=if n<other{n}else{other};
        let words=words_for(p.tickets(),keep,65536);
        &&& words*m<=65536*v+k*m && 65536*v<=words*m+k*m
        &&& c.len()<=93 ==> words*m<=65536*v+46*m && 65536*v<=words*m+46*m
    }),
{
    group_profile(p,c,keep,c.len());count_words(p.tickets(),keep,c.len(),65536);event_bound(c,keep);
    let (n,v,w)=event(c,keep,c.len());let other=(c.len()-n) as nat;
    piece(c,keep,c.len());
    if c.len()<=93 {
        let k=if n<other{n}else{other};
        assert(k<=46);
        assert(k*prefix(c,c.len())<=46*prefix(c,c.len())) by(nonlinear_arith)
            requires k<=46;
    }
}

}
