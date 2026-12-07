//! Acceptance probabilities for one fixed, addressed prefix of an actual response.
//! Each comparison block contains one returned call for every possible public word.
use super::*;
use crate::{buckets,interval_policy as ip,weighted};
use committed_application as committed;

verus! {

pub ghost struct Window { pub socket:usize, pub upper:u32, pub cap:u32, pub count:usize }
impl Window {
    pub open spec fn valid(self)->bool { 0<self.upper<=256 && self.cap<=61440 && 0<self.count<=4 }
    pub open spec fn sizes(self)->nat { ip::size(self.upper,self.cap) }
    pub open spec fn constant(self)->bool {
        self.count<=2 || (self.count==3 && self.sizes()<=230) || self.sizes()==1
    }
    pub open spec fn proposed(self,w:u16)->u32 { ip::selected(self.upper,self.cap,w) }
}
pub type Source<H> = spec_fn(nat)->ip::Source<H>;
pub type Comparison<K> = spec_fn(nat,nat)->ip::Chosen<K>;

pub open spec fn source_rows<C:Primitives,H:real::Checkpoint>(rows:Source<H>,m:nat,h:Window)->bool {
    forall|i:nat| i<m ==> (#[trigger] rows(i)).valid::<C>(h.socket,h.upper,h.cap,h.count)
}
pub open spec fn uniform_words<C:Primitives,K:committed::Checkpoint>(rows:Comparison<K>,q:nat,h:Window)->bool {
    forall|j:nat,i:nat| j<q && i<65536 ==> {
        let x=#[trigger] rows(j,i); x.valid::<C>(h.socket,h.upper,h.cap,h.count) && x.word()==i as u16
    }
}

pub open spec fn source_scores<H:real::Checkpoint>(rows:Source<H>,m:nat,h:Window,f:Test)->Scores
    decreases m,
{
    if m==0 {zero()} else {
        let i=(m-1) as nat;let s=rows(i);let c=s.cut();
        add(source_scores(rows,i,h,f),row(f,ip::prefix(s.body(),h.count),c.bytes,c.initial_header()))
    }
}
pub open spec fn proposed_matches<H:real::Checkpoint>(rows:Source<H>,m:nat,h:Window)->nat
    decreases m,
{
    if m==0 {0} else {
        let i=(m-1) as nat;
        proposed_matches(rows,i,h)+ip::match_count(rows(i).body(),h.sizes(),h.count)
    }
}
pub open spec fn block_scores<K:committed::Checkpoint>(rows:Comparison<K>,j:nat,n:nat,h:Window,f:Test)->Scores
    decreases n,
{
    if n==0 {zero()} else {
        let i=(n-1) as nat;let x=rows(j,i);let c=x.record().cut();
        add(block_scores(rows,j,i,h,f),row(f,ip::prefix(h.proposed(x.word()),h.count),c.bytes,c.initial_header()))
    }
}
pub open spec fn comparison_scores<K:committed::Checkpoint>(rows:Comparison<K>,q:nat,h:Window,f:Test)->Scores
    decreases q,
{
    if q==0 {zero()} else {
        let j=(q-1) as nat;
        add(comparison_scores(rows,j,h,f),block_scores(rows,j,65536,h,f))
    }
}

/// Count votes from the published and empty classes when the published prefix is constant.
pub open spec fn publication_votes(s:Scores,n:nat,h:Window,f:Test)->bool {
    s.returned==(if f(ip::prefix(0,h.count)){(n-s.absent) as nat}else{0nat})
        +(if f(Seq::empty()){s.absent}else{0nat})
}

proof fn constant_prefix(h:Window,body:u32)
    requires h.valid(),body<h.sizes(),h.constant(),
    ensures ip::prefix(body,h.count)==ip::prefix(0,h.count),
{
    buckets::band_limits(h.upper,h.cap);
    ip::prefix_class(body,0,h.count);
}
proof fn aggregate(a:Scores,b:Scores,n:nat,m:nat,h:Window,f:Test)
    requires a.absent<=n,b.absent<=m,publication_votes(a,n,h,f),publication_votes(b,m,h,f),
    ensures publication_votes(add(a,b),n+m,h,f),
{}
proof fn block<C:Primitives,K:committed::Checkpoint>(
    ys:Comparison<K>,h:Window,f:Test,q:nat,j:nat,n:nat,body:u32,
)
    requires h.valid(),uniform_words::<C,K>(ys,q,h),j<q,n<=65536,body<h.sizes(),
    ensures ({
        let r=block_scores(ys,j,n,h,f);
        let hits=weighted::draws(ip::labels(h.sizes(),h.count),ip::class(body,h.count),n);
        &&& shift(r,f(Seq::empty())) && r.absent<=n && r.returned<=n && r.proposed<=n && hits<=n
        &&& if f(ip::prefix(body,h.count)){hits<=r.proposed}else{hits+r.proposed<=n}
        &&& h.constant() ==> publication_votes(r,n,h,f)
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;block::<C,K>(ys,h,f,q,j,i,body);
        let x=ys(j,i);let c=x.record().cut();
        let z=h.proposed(x.word());let bytes=ip::prefix(z,h.count);
        let rank=ip::class(body,h.count);let labels=ip::labels(h.sizes(),h.count);
        assert(x.valid::<C>(h.socket,h.upper,h.cap,h.count) && x.word()==i as u16);
        buckets::band_limits(h.upper,h.cap); assert(z<h.sizes());
        ip::prefix_class(z,body,h.count);
        assert(labels[(i%h.sizes()) as int]==ip::class(z,h.count));
        assert(weighted::draws(labels,rank,n)==weighted::draws(labels,rank,i)
            +if ip::class(z,h.count)==rank{1nat}else{0nat});
        let old=block_scores(ys,j,i,h,f);let one=row(f,bytes,c.bytes,c.initial_header());
        shifted(old,one,f(Seq::empty()));
        if h.constant(){constant_prefix(h,z);aggregate(old,one,i,1,h,f);}
    }
}
proof fn blocks<C:Primitives,K:committed::Checkpoint>(ys:Comparison<K>,h:Window,f:Test,q:nat,end:nat,body:u32)
    requires h.valid(),uniform_words::<C,K>(ys,q,h),end<=q,body<h.sizes(),
    ensures ({
        let r=comparison_scores(ys,end,h,f);let n=65536*end;
        let hits=ip::match_count(body,h.sizes(),h.count)*end;
        &&& shift(r,f(Seq::empty())) && r.absent<=n && r.returned<=n && r.proposed<=n && hits<=n
        &&& if f(ip::prefix(body,h.count)){hits<=r.proposed}else{hits+r.proposed<=n}
        &&& h.constant() ==> publication_votes(r,n,h,f)
    }),
    decreases end,
{
    if end>0 {
        let j=(end-1) as nat;blocks::<C,K>(ys,h,f,q,j,body);
        block::<C,K>(ys,h,f,q,j,65536,body);
        buckets::band_limits(h.upper,h.cap);ip::word_counts(body,h.sizes(),h.count);
        let match_words=ip::match_count(body,h.sizes(),h.count);
        assert(match_words*end==match_words*j+match_words) by(nonlinear_arith) requires end==j+1;
        let old=comparison_scores(ys,j,h,f);let part=block_scores(ys,j,65536,h,f);
        shifted(old,part,f(Seq::empty()));
        if h.constant(){aggregate(old,part,65536*j,65536,h,f);}
    }
}

proof fn distribute(a:nat,b:nat,c:nat)
    ensures (a+b)*c==a*c+b*c,c*(a+b)==c*a+c*b,
{ assert((a+b)*c==a*c+b*c && c*(a+b)==c*a+c*b) by(nonlinear_arith); }

/// A public lower bound on match words before either experiment is sampled.
pub open spec fn guaranteed(h:Window)->nat {
    if h.constant() {65536}
    else if h.count==3 && h.sizes()==36865 {27}
    else {65536nat/h.sizes()}
}

proof fn minimum(body:u32,h:Window)
    requires h.valid(),body<h.sizes(),
    ensures 65536nat/h.sizes()<=guaranteed(h)<=ip::match_count(body,h.sizes(),h.count),
        h.sizes()==36865 && body==36864 && h.count==3 ==> ip::match_count(body,h.sizes(),h.count)==27,
{
    buckets::band_limits(h.upper,h.cap);let n=h.sizes();
    ip::word_counts(body,n,h.count);
    let floor=65536nat/n;let hits=ip::match_count(body,n,h.count);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(65536,1,n as int);
    if h.constant() {
        if h.count>2 {
            assert(ip::width(body,h.count,n)==n);
            assert(ip::width(body,h.count,65536nat%n)==65536nat%n);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(65536,n as int);
            assert(floor*n==n*floor) by(nonlinear_arith);
        }
        assert(hits==65536 && guaranteed(h)==65536);
    } else if h.count==3 && n==36865 {
        assert(65536nat/36865==1 && 65536nat%36865==28671) by(compute);
        let band=buckets::bucket(body);
        assert(band<=144);
        if band==0 {assert(ip::width(body,h.count,n)==230);}
        else if band==144 {assert(ip::width(body,h.count,n)==27);}
        else {assert(ip::width(body,h.count,n)==256);}
        let width=ip::width(body,h.count,n);
        let tail=ip::width(body,h.count,65536nat%n);
        assert(hits==floor*width+tail);
        assert(floor==1 && 65536nat%n==28671);
        assert(floor*width==width) by(nonlinear_arith) requires floor==1;
        assert(hits==width+tail && width>=27);
        assert(guaranteed(h)==27 && floor==1 && hits>=27);
        if body==36864 {assert(band==144 && ip::width(body,3,28671)==0 && hits==27);}
    } else {
        if h.count==3 {
            let width=ip::width(body,h.count,n);
            assert(floor<=floor*width) by(nonlinear_arith) requires width>=1;
        }
        assert(guaranteed(h)==floor && hits>=floor);
    }
}

proof fn source<C:Primitives,H:real::Checkpoint,K:committed::Checkpoint>(
    xs:Source<H>,ys:Comparison<K>,h:Window,f:Test,m:nat,q:nat,end:nat,
)
    requires h.valid(),source_rows::<C,H>(xs,m,h),uniform_words::<C,K>(ys,q,h),end<=m,
    ensures ({
        let l=source_scores(xs,end,h,f);let r=comparison_scores(ys,q,h,f);let d=65536*q;
        let saved=proposed_matches(xs,end,h);let floor=guaranteed(h);
        &&& shift(l,f(Seq::empty())) && l.absent<=end && l.returned<=end && l.proposed<=end
        &&& h.constant() ==> publication_votes(l,end,h,f)
        &&& floor*end<=saved<=65536*end
        &&& l.proposed*d+saved*q<=r.proposed*end+end*d
        &&& r.proposed*end+saved*q<=l.proposed*d+end*d
    }),
    decreases end,
{
    if end>0 {
        let i=(end-1) as nat;source::<C,H,K>(xs,ys,h,f,m,q,i);
        let x=xs(i);let c=x.cut();let body=x.body();
        let p=ip::prefix(body,h.count);let one=row(f,p,c.bytes,c.initial_header());
        let old=source_scores(xs,i,h,f);let r=comparison_scores(ys,q,h,f);let d=65536*q;
        let saved=proposed_matches(xs,i,h);let mz=ip::match_count(body,h.sizes(),h.count);
        let floor=guaranteed(h);
        assert(x.valid::<C>(h.socket,h.upper,h.cap,h.count));
        buckets::band_limits(h.upper,h.cap);
        blocks::<C,K>(ys,h,f,q,q,body);
        minimum(body,h);
        block_bound(body,h);
        shifted(old,one,f(Seq::empty()));
        if h.constant(){constant_prefix(h,body);aggregate(old,one,i,1,h,f);}
        distribute(saved,mz,q);distribute(i,1,r.proposed);distribute(i,1,d);
        distribute(old.proposed,one.proposed,d);distribute(i,1,floor);
        if f(p) { assert(one.proposed==1); } else { assert(one.proposed==0); }
    }
}

proof fn block_bound(body:u32,h:Window)
    requires h.valid(),body<h.sizes(),
    ensures ip::match_count(body,h.sizes(),h.count)<=65536,
{
    buckets::band_limits(h.upper,h.cap);let n=h.sizes();
    let width=ip::width(body,h.count,n);let tail=ip::width(body,h.count,65536nat%n);
    let f=65536nat/n;let rem=65536nat%n;
    assert(width<=n && tail<=rem);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(65536,n as int);
    assert(f*width<=f*n && f*n==n*f) by(nonlinear_arith) requires width<=n;
}

pub open spec fn distance(a:nat,b:nat)->nat {if a>=b{(a-b) as nat}else{(b-a) as nat}}

proof fn published_only(l:Scores,r:Scores,m:nat,d:nat,h:Window,f:Test)
    requires l.absent<=m,r.absent<=d,publication_votes(l,m,h,f),publication_votes(r,d,h,f),
    ensures distance(l.returned*d,r.returned*m)==if f(ip::prefix(0,h.count))==f(Seq::empty()){0nat}
        else{distance(l.absent*d,r.absent*m)},
{
    assert(m*d==d*m) by(nonlinear_arith);
    if f(ip::prefix(0,h.count)) {
        if f(Seq::empty()) {
            assert(l.returned==m && r.returned==d && distance(l.returned*d,r.returned*m)==0);
        } else {
            assert(l.returned+l.absent==m && r.returned+r.absent==d);
            distribute(l.returned,l.absent,d);distribute(r.returned,r.absent,m);
            assert(l.returned*d+l.absent*d==r.returned*m+r.absent*m);
            if l.returned*d>=r.returned*m {
                assert(l.absent*d<=r.absent*m);
                assert(distance(l.returned*d,r.returned*m)==distance(l.absent*d,r.absent*m));
            } else {
                assert(l.absent*d>=r.absent*m);
                assert(distance(l.returned*d,r.returned*m)==distance(l.absent*d,r.absent*m));
            }
        }
    } else if f(Seq::empty()) {
        assert(l.returned==l.absent && r.returned==r.absent);
    } else { assert(l.returned==0 && r.returned==0 && distance(l.returned*d,r.returned*m)==0); }
}

/// Compare votes on the returned bytes, counting all parked rows, including silent ones.
/// Applying this law to an experiment requires each enumeration to cover its own actual
/// population at the preselected cut and the comparison word to be independently uniform.
pub proof fn returned_prefix<C:Primitives,H:real::Checkpoint,K:committed::Checkpoint>(
    xs:Source<H>,ys:Comparison<K>,h:Window,f:Test,m:nat,q:nat,
)
    requires h.valid(),m>0,q>0,source_rows::<C,H>(xs,m,h),uniform_words::<C,K>(ys,q,h),
    ensures ({
        let l=source_scores(xs,m,h,f);let r=comparison_scores(ys,q,h,f);let d=65536*q;
        let gap=distance(l.returned*d,r.returned*m);let omissions=maximum(l.absent*d,r.absent*m);
        let saved=proposed_matches(xs,m,h);let floor=guaranteed(h);
        &&& l.returned<=m && l.absent<=m && r.returned<=d && r.absent<=d
        &&& 65536nat/h.sizes()<=floor && floor*m<=saved<=65536*m
        &&& gap+saved*q<=m*d+omissions
        &&& h.constant() ==> gap==if f(ip::prefix(0,h.count))==f(Seq::empty()){0nat}
            else{distance(l.absent*d,r.absent*m)}
    }),
{
    buckets::band_limits(h.upper,h.cap);
    minimum(0,h);source::<C,H,K>(xs,ys,h,f,m,q,m);blocks::<C,K>(ys,h,f,q,q,0);
    let l=source_scores(xs,m,h,f);let r=comparison_scores(ys,q,h,f);let d=65536*q;
    scaled_shift(l,f(Seq::empty()),d);scaled_shift(r,f(Seq::empty()),m);
    if h.constant(){published_only(l,r,m,d,h,f);}
}
}
