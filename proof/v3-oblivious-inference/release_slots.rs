//! Fixed-size release draw and tests on the nanosecond recipient clock.
use crate::adaptive_dispatch as a;
use crate::recipient_probes as p;
use crate::release_jitter as j;
use vstd::prelude::*;

verus! {
pub open spec fn slots(word:nat)->(nat,nat) { (word%1024,(word/1024)%1024) }
pub open spec fn pack(high:nat,w:nat,c:nat)->nat { high*1048576+c*1024+w }

// Bijection between three bytes and a spare nibble plus two independent
// uniform ten-bit indices. Each index pair has exactly sixteen preimages.
pub proof fn decode(word:nat,high:nat,w:nat,c:nat)
    requires word<16777216,high<16,w<1024,c<1024,
    ensures slots(word).0<1024,slots(word).1<1024,word/1048576<16,
        pack(word/1048576,slots(word).0,slots(word).1)==word,
        pack(high,w,c)<16777216,slots(pack(high,w,c))==(w,c), pack(high,w,c)/1048576==high,
{
    let upper=word/1024;
    assert(word==upper*1024+word%1024);
    assert(upper==(upper/1024)*1024+upper%1024);
    assert((upper/1024)*1048576<=word<(upper/1024+1)*1048576);
    assert(word/1048576==upper/1024);
    let raw=pack(high,w,c);
    assert(raw/1024==high*1024+c);
    assert(raw%1024==w);
}

pub open spec fn accepts(f:j::Test)->spec_fn(nat)->bool {
    |raw:nat| f(slots(raw).0,slots(raw).1)
}

proof fn row(high:nat,c:nat,n:nat,f:j::Test)
    requires high<16,c<1024,n<=1024,
    ensures j::line(pack(high,0,c),n,accepts(f))==j::line(0,n,|w:nat| f(w,c)),
    decreases n,
{
    if n>0 {
        let w=(n-1) as nat;row(high,c,w,f);
        decode(pack(high,w,c),high,w,c);
    }
}
proof fn extra_column(n:nat,c:nat,f:j::Test)
    ensures j::grid(0,n,j::Span{start:0,width:c+1},f)==
        j::grid(0,n,j::Span{start:0,width:c},f)+j::line(0,n,|w:nat| f(w,c)),
    decreases n,
{
    if n>0 {
        let w=(n-1) as nat;extra_column(w,c,f);
        let col=|z:nat| f(w,z);
        assert(j::line(0,c+1,col)==j::line(0,c,col)+(if f(w,c) {1nat} else {0nat}));
    }
}
proof fn empty_columns(n:nat,f:j::Test)
    ensures j::grid(0,n,j::Span{start:0,width:0},f)==0,
    decreases n,
{ if n>0 {empty_columns((n-1) as nat,f);} }

proof fn block(high:nat,cols:nat,f:j::Test)
    requires high<16,cols<=1024,
    ensures j::line(high*1048576,cols*1024,accepts(f))==
        j::grid(0,1024,j::Span{start:0,width:cols},f),
    decreases cols,
{
    if cols>0 {
        let c=(cols-1) as nat;block(high,c,f);row(high,c,1024,f);
        j::line_split(high*1048576,c*1024,1024,accepts(f));
        extra_column(1024,c,f);
    } else {empty_columns(1024,f);}
}

// Link the integer-law acceptance probabilities used by the caller directly
// to the stopped-test numerator and residual numerator of full_views.
pub proof fn word_count(blocks:nat,f:j::Test)
    requires blocks<=16,
    ensures j::line(0,blocks*1048576,accepts(f))==blocks*j::count(domain(),f),
    decreases blocks,
{
    if blocks>0 {
        let h=(blocks-1) as nat;word_count(h,f);block(h,1024,f);
        j::line_split(0,h*1048576,1048576,accepts(f));
        assert(blocks*j::count(domain(),f)==h*j::count(domain(),f)+j::count(domain(),f))
            by(nonlinear_arith) requires blocks==h+1;
    } else {assert(blocks*j::count(domain(),f)==0) by(nonlinear_arith) requires blocks==0;}
}

pub proof fn selected_wakes(eof:nat,word:nat)
    requires word<16777216,
    ensures ({
        let (w,c)=slots(word);
        let wi=crate::wake_schedule::selected(w*250000);
        let ci=crate::wake_schedule::selected(c*250000);
        &&& wi==w && ci==c
        &&& crate::wake_schedule::deadline(eof,wi)==at(eof+1000000000,w)
        &&& crate::wake_schedule::deadline(eof,1025+ci)==at(eof+1400000000,c)
    }),
{decode(word,0,0,0);}

pub open spec fn at(base:nat,i:nat)->nat { base+i*250000 }
pub open spec fn bins(delay:nat)->nat { (delay+249999)/250000 }
pub open spec fn project(times:Seq<nat>,base:nat)->Seq<nat> decreases times.len() {
    if times.len()==0 {Seq::empty()} else {
        seq![((times[0]-base) as nat)/250000]+project(times.drop_first(),base)
    }
}
proof fn projection(times:Seq<nat>,base:nat,i:nat,delay:nat)
    ensures project(times,base).len()==times.len(),
        a::hit(times,at(base,i),delay) ==> a::hit(project(times,base),i,bins(delay)),
    decreases times.len(),
{
    if times.len()>0 {
        let tail=project(times.drop_first(),base);
        let all=project(times,base);
        assert(all.drop_first() =~= tail);
        projection(times.drop_first(),base,i,delay);
        if at(base,i)<=times[0]<at(base,i)+delay {
            assert(i<=all[0]<i+bins(delay));
        }
    }
}

pub open spec fn domain()->j::Targets {
    let span=j::Span{start:0,width:1024}; j::Targets{write:span,close:span}
}

// Any full-view mismatch is covered by a residual event or a probe in
// one of two delay windows. The close probe list may depend on write slot.
pub proof fn count_cover(n:nat,budget:nat,wp:Seq<nat>,cp:spec_fn(nat)->Seq<nat>,
    dw:nat,dc:nat,bad:j::Test,diff:j::Test)
    requires n<=1024,wp.len()<=budget,
        forall|w:nat| w<n ==> (#[trigger] cp(w)).len()<=budget,
        forall|w:nat,c:nat| w<n && c<1024 && #[trigger] diff(w,c) ==>
            bad(w,c) || a::hit(wp,w,dw) || a::hit(cp(w),c,dc),
    ensures j::grid(0,n,domain().close,diff)<=j::grid(0,n,domain().close,bad)+
        j::line(0,n,|w:nat| a::hit(wp,w,dw))*1024+n*(budget*dc),
    decreases n,
{
    if n>0 {
        let w=(n-1) as nat; let span=domain().close;
        count_cover(w,budget,wp,cp,dw,dc,bad,diff);
        let row=|c:nat| diff(w,c);let extra=|c:nat| bad(w,c);
        let close=|c:nat| a::hit(cp(w),c,dc);
        let writes=|k:nat| a::hit(wp,k,dw);
        if writes(w) {a::max_line(0,1024,row);} else {
            a::monotone(0,1024,row,|c:nat| extra(c)||close(c));
            a::union_line(0,1024,extra,close); a::width(cp(w),0,1024,dc);
            assert(cp(w).len()*dc<=budget*dc) by(nonlinear_arith) requires cp(w).len()<=budget;
        }
        assert(j::grid(0,n,span,diff)==j::grid(0,w,span,diff)+j::line(0,1024,row));
        assert(j::grid(0,n,span,bad)==j::grid(0,w,span,bad)+j::line(0,1024,extra));
        assert(j::line(0,n,writes)==j::line(0,w,writes)+(if writes(w) {1nat} else {0nat}));
        assert(n*(budget*dc)==w*(budget*dc)+budget*dc) by(nonlinear_arith) requires n==w+1;
    } else {assert(n*(budget*dc)==0) by(nonlinear_arith) requires n==0;}
}

pub proof fn full_views<S,V>(eof:nat,driver:a::Driver<S>,initial:S,d:Seq<u8>,budget:nat,
    actual:a::Arms,left:a::Full<V>,right:a::Full<V>,view:spec_fn(S)->V,test:spec_fn(V)->bool,dw:nat,dc:nat)
    ensures ({
        let bad=residual(eof,driver,initial,d,budget,actual,left,right,view,dw,dc);
        let t=domain();
        let cost=j::count(t,bad)+budget*bins(dw)*1024+1024*(budget*bins(dc));
        let x=j::count(t,|w:nat,c:nat| test(left(w,c)));
        let y=j::count(t,|w:nat,c:nat| test(right(w,c)));
        &&& x<=y+cost && y<=x+cost
    }),
{
    let wb=eof+1000000000;let cb=eof+1400000000;
    let s=a::State{h:Seq::empty(),used:0,last:0};
    let policy=a::policy_of(driver,initial);
    let times=a::probes(policy,s,d,None,budget);
    let wp=project(times,wb);
    let close=|w:nat| a::probes(policy,s,d,Some(at(wb,w)),budget);
    let cp=|w:nat| project(close(w),cb);
    let bad=residual(eof,driver,initial,d,budget,actual,left,right,view,dw,dc);
    let l=|w:nat,c:nat| test(left(w,c));let r=|w:nat,c:nat| test(right(w,c));
    let diff=|w:nat,c:nat| l(w,c)!=r(w,c);
    projection(times,wb,0,dw);a::cover(policy,s,d,None,budget,0,dw);
    assert forall|w:nat| w<1024 implies (#[trigger] cp(w)).len()<=budget by {
        projection(close(w),cb,0,dc);a::cover(policy,s,d,Some(at(wb,w)),budget,0,dc);
    }
    assert forall|w:nat,c:nat| w<1024 && c<1024 && #[trigger] diff(w,c) implies
        bad(w,c)||a::hit(wp,w,bins(dw))||a::hit(cp(w),c,bins(dc)) by {
        let wt=at(wb,w);let ct=at(cb,c);
        projection(times,wb,w,dw);projection(close(w),cb,c,dc);
        a::cover(policy,s,d,None,budget,wt,dw);a::cover(policy,s,d,Some(wt),budget,ct,dc);
        if !bad(w,c) && !a::hit(wp,w,bins(dw)) && !a::hit(cp(w),c,bins(dc)) {
            let (u,v)=(actual.left)(w,c);let (x,y)=(actual.right)(w,c);
            if (u,v)!=(x,y) {
                a::missed(policy,s,d,wt,ct,u,v,dw,dc,budget);
                a::missed(policy,s,d,wt,ct,x,y,dw,dc,budget);
                a::reconstruct(driver,initial,s,d,u,v,budget); a::reconstruct(driver,initial,s,d,x,y,budget);
            }
        }
    }
    count_cover(1024,budget,wp,cp,bins(dw),bins(dc),bad,diff);
    a::width(wp,0,1024,bins(dw));
    assert(wp.len()*bins(dw)<=budget*bins(dw)) by(nonlinear_arith) requires wp.len()<=budget;
    let t=domain();assert(j::shared(t,t)==t);j::padded(t,t,l,r,diff);
}

pub open spec fn residual<S,V>(eof:nat,driver:a::Driver<S>,initial:S,d:Seq<u8>,budget:nat,
    actual:a::Arms,left:a::Full<V>,right:a::Full<V>,view:spec_fn(S)->V,dw:nat,dc:nat)->j::Test {
    |w:nat,c:nat| {
        let wt=at(eof+1000000000,w);let ct=at(eof+1400000000,c);
        let (u,v)=(actual.left)(w,c);let (x,y)=(actual.right)(w,c);
        // Identical dispatch gives the common driver identical inputs even
        // across a long platform pause. Only unequal dispatch needs a limit.
        ||| (u,v)!=(x,y) && (!a::on_time(wt,ct,(u,v),dw,dc) || !a::on_time(wt,ct,(x,y),dw,dc))
        ||| left(w,c)!=view(a::drive(driver,initial,d,0,0,u,v,budget))
        ||| right(w,c)!=view(a::drive(driver,initial,d,0,0,x,y,budget))
    }
}
}
