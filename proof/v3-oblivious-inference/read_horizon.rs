//! Bounds for arbitrary finite continuations of a checked observation prefix.
use crate::{joint as j,read_history_law as hist,read_tape_law as tape,isolated_counts as count};
use vstd::prelude::*;

verus! {
pub type View<P>=(Seq<P>,bool);
pub open spec fn view<P>(h:Seq<P>,depth:nat)->View<P> {
    if h.len()>depth {(h.take(depth as int),true)} else {(h,false)}
}
// Remembers whether another round exists without executing that round.
pub open spec fn truncated<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    s:S,h:j::History<P>,coins:Seq<C>,depth:nat)->View<j::Round<P>> decreases depth,
{
    if coins.len()==0 || e(h).is_none() {(h,false)}
    else if depth==0 {(h,true)}
    else {
        let (z,row)=j::advance(w,f,s,h,e(h).unwrap(),coins[0]);
        truncated(w,e,f,z,h.push(row),coins.skip(1),(depth-1) as nat)
    }
}
pub proof fn correct<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    s:S,h:j::History<P>,coins:Seq<C>,depth:nat)
    ensures truncated(w,e,f,s,h,coins,depth)==view(j::run(w,e,f,s,h,coins),h.len()+depth),
    decreases depth,
{
    if coins.len()>0 && e(h).is_some() {
        let (z,row)=j::advance(w,f,s,h,e(h).unwrap(),coins[0]);
        if depth==0 {
            let end=j::run(w,e,f,s,h,coins);j::retains(w,e,f,z,h.push(row),coins.skip(1));
            assert(h.push(row).is_prefix_of(end));assert(end.take(h.len() as int) =~= h);
        } else {correct(w,e,f,z,h.push(row),coins.skip(1),(depth-1) as nat);}
    }
}
pub open spec fn head<C>(coins:Seq<C>,d:nat)->Seq<C> {
    if coins.len()<=d {coins} else {coins.take(d as int)}
}
pub proof fn prefix_law<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    s:S,h:j::History<P>,coins:Seq<C>,other:Seq<C>,d:nat)
    requires head(coins,d)==head(other,d),(coins.len()>d)==(other.len()>d),
    ensures truncated(w,e,f,s,h,coins,d)==truncated(w,e,f,s,h,other,d),
    decreases d,
{
    if coins.len()>0 && d>0 && e(h).is_some() {
        assert(head(coins,d)[0]==coins[0]);assert(head(other,d)[0]==other[0]);
        let (z,row)=j::advance(w,f,s,h,e(h).unwrap(),coins[0]);let rem=(d-1) as nat;
        assert(head(coins.skip(1),rem) =~= head(coins,d).skip(1));
        assert(head(other.skip(1),rem) =~= head(other,d).skip(1));
        prefix_law(w,e,f,z,h.push(row),coins.skip(1),other.skip(1),rem);
    }
}
pub open spec fn map<X,Y>(xs:tape::Samples<X>,g:spec_fn(X)->Y)->tape::Samples<Y> {
    xs.map(|_,x:(X,nat)|(g(x.0),x.1))
}
proof fn mapped<X,Y>(xs:tape::Samples<X>,g:spec_fn(X)->Y,f:spec_fn(Y)->bool)
    ensures tape::event(map(xs,g),f)==tape::event(xs,|v:X|f(g(v))),
    decreases xs.len(),
{
    if xs.len()>0 {let ys=map(xs,g);let x=xs.last();
        assert(x==xs[xs.len()-1]);assert(ys.last()==ys[xs.len()-1]);
        assert(ys.drop_last() =~= map(xs.drop_last(),g));mapped(xs.drop_last(),g,f);}
}
pub open spec fn batches<H>(xs:tape::Samples<H>)->Seq<hist::Batch<H>> {
    xs.map(|_,x:(H,nat)|hist::Batch{weight:x.1,run:|_:nat|x.0})
}
proof fn event_law<H>(xs:tape::Samples<H>,f:spec_fn(H)->bool)
    ensures hist::law(batches(xs),1,f)==tape::event(xs,f),
    decreases xs.len(),
{
    if xs.len()>0 {
        let bs=batches(xs);assert(bs.last()==bs[xs.len()-1] && xs.last()==xs[xs.len()-1]);
        assert(bs.drop_last() =~= batches(xs.drop_last()));event_law(xs.drop_last(),f);
        let x=xs.last();let z=bs.last();let test=hist::select(z,f);
        assert(test(0)==f(x.0));assert(z.weight==x.1);
        reveal_with_fuel(crate::progress_forecast::votes,2);
        if f(x.0) {assert(crate::progress_forecast::votes(test,1)==1);}
        else {assert(crate::progress_forecast::votes(test,1)==0);}
        let term=if f(x.0) {x.1} else {0nat};
        assert(z.weight*crate::progress_forecast::votes(test,1)==term) by(nonlinear_arith) requires z.weight==x.1, crate::progress_forecast::votes(test,1)==if f(x.0) {1nat} else {0nat}, term==if f(x.0) {x.1} else {0nat};
        assert(hist::law(bs,1,f)==hist::law(bs.drop_last(),1,f)+term);
        assert(tape::event(xs,f)==tape::event(xs.drop_last(),f)+term);
    }
}
pub open spec fn total<H>(xs:tape::Samples<H>)->nat {tape::event(xs,hist::all())}
pub open spec fn common<H>(l:tape::Samples<H>,r:tape::Samples<H>)->nat {
    hist::common_units(tape::labels(l),tape::column(l),tape::column(r),total(l),total(r))
}
pub open spec fn best<H>(l:tape::Samples<H>,r:tape::Samples<H>)->spec_fn(H)->bool {
    hist::optimal_event(tape::labels(l),tape::column(l),tape::column(r),total(l),total(r))
}
proof fn exact<H>(l:tape::Samples<H>,r:tape::Samples<H>,test:spec_fn(H)->bool)
    ensures ({
        let a=total(l);let b=total(r);let c=common(l,r);let f=best(l,r);
        &&& tape::event(l,test)*b+c<=a*b+tape::event(r,test)*a
        &&& tape::event(l,f)*b+c==a*b+tape::event(r,f)*a
    }),
{
    let hs=tape::labels(l);let xs=batches(r);let p=tape::column(l);let q=tape::column(r);
    tape::pushforward(l,hist::all());tape::pushforward(l,test);tape::pushforward(l,best(l,r));
    event_law(r,hist::all());event_law(r,test);event_law(r,best(l,r));
    assert(q =~= (|h:H|hist::law(xs,1,|v:H|v==h))) by {
        assert forall|h:H| #[trigger] q(h)==hist::law(xs,1,|v:H|v==h) by {event_law(r,|v:H|v==h);}
    }
    hist::exact_gap(hs,p,xs,1,test);
}
pub open spec fn stopped_credit<P>(l:tape::Samples<View<P>>,r:tape::Samples<View<P>>)->spec_fn(View<P>)->nat {
    |h:View<P>|if h.1 {0nat} else {count::min(tape::column(l)(h)*total(r),tape::column(r)(h)*total(l))}
}
pub open spec fn cut_at<P>(d:nat)->spec_fn(Seq<P>)->View<P> {|v|view(v,d)}
pub open spec fn full_tag<P>()->spec_fn(Seq<P>)->View<P> {|v|(v,false)}
proof fn same_total<X,Y>(xs:tape::Samples<X>,g:spec_fn(X)->Y)
    ensures total(map(xs,g))==total(xs),
{
    mapped(xs,g,hist::all());assert((|v:X|hist::all()(g(v))) =~= hist::all());
}
pub open spec fn eq_to<H>(h:H)->spec_fn(H)->bool {|v:H|v==h}
proof fn col_law<H>(xs:tape::Samples<H>,h:H)
    ensures tape::column(xs)(h)==tape::event(xs,eq_to(h)), hist::law(batches(xs),1,eq_to(h))==tape::column(xs)(h),
{event_law(xs,eq_to(h));}
proof fn closed_atom<P>(xs:tape::Samples<Seq<P>>,depth:nat,h:View<P>)
    requires !h.1,h.0.len()<=depth,
    ensures tape::column(map(xs,cut_at(depth)))(h)==tape::column(map(xs,full_tag()))(h),
{
    let a=cut_at::<P>(depth);let b=full_tag::<P>();let f=eq_to(h);col_law(map(xs,a),h);col_law(map(xs,b),h);
    mapped(xs,a,f);mapped(xs,b,f);assert((|v:Seq<P>|f(a(v))) =~= (|v:Seq<P>|f(b(v))));
    assert(tape::event(map(xs,a),f)==tape::event(map(xs,b),f));
    assert(tape::column(map(xs,a))(h)==tape::event(map(xs,a),f));
    assert(tape::column(map(xs,b))(h)==tape::event(map(xs,b),f));
}
proof fn bounded_label<P>(xs:tape::Samples<Seq<P>>,depth:nat,h:View<P>)
    requires tape::labels(map(xs,cut_at(depth))).contains(h),
    ensures h.0.len()<=depth,
    decreases xs.len(),
{
    if xs.len()>0 {
        let ys=map(xs,cut_at(depth));let pre=xs.drop_last();let last=xs.last();
        assert(ys.drop_last() =~= map(pre,cut_at(depth)));
        assert(ys.last()==ys[xs.len()-1] && last==xs[xs.len()-1]);
        if ys.last().0!=h {bounded_label(pre,depth,h);}
    }
}
// The gap in cross-multiplied units equals total(l)*total(r)-common(l,r).
// The lower and upper endpoints require only the two censored laws.
proof fn partial<H>(hs:Seq<H>,bs:Seq<hist::Batch<H>>,cs:Seq<hist::Batch<H>>,lo:spec_fn(H)->nat,ft:spec_fn(H)->bool)
    requires hs.no_duplicates(),forall|i:int| 0<=i<hs.len() ==> ({
        let h=#[trigger] hs[i];
        &&& lo(h)<=hist::law(bs,1,eq_to(h))*hist::law(cs,1,hist::all())
        &&& lo(h)<=hist::law(cs,1,eq_to(h))*hist::law(bs,1,hist::all())
    }),
    ensures hist::law(bs,1,ft)*hist::law(cs,1,hist::all())+hist::named(hs,lo,hist::all())
        <=hist::law(bs,1,hist::all())*hist::law(cs,1,hist::all())+hist::law(cs,1,ft)*hist::law(bs,1,hist::all()),
{hist::partial_bound(hs,bs,1,cs,1,lo,ft);}
pub proof fn interval<P>(l:tape::Samples<Seq<P>>,r:tape::Samples<Seq<P>>,depth:nat)
    ensures ({
        let cut=cut_at::<P>(depth);let a=map(l,cut);let b=map(r,cut);
        let stopped=hist::named(tape::labels(a),stopped_credit(a,b),hist::all());
        stopped<=common(l,r)<=common(a,b)
    }),
{
    let cut=cut_at::<P>(depth);let tag=full_tag::<P>();
    let a=map(l,cut);let b=map(r,cut);let x=map(l,tag);let y=map(r,tag);
    same_total(l,cut);same_total(r,cut);same_total(l,tag);same_total(r,tag);
    assert((|v:Seq<P>|hist::all()(cut(v))) =~= hist::all());
    assert((|v:Seq<P>|hist::all()(tag(v))) =~= hist::all());
    let coarse=best(a,b);
    exact(a,b,coarse);mapped(l,cut,coarse);mapped(r,cut,coarse);exact(l,r,|v:Seq<P>|coarse(cut(v)));
    let hs=tape::labels(a);let lo=stopped_credit(a,b);
    let bs=batches(x);let cs=batches(y);event_law(x,hist::all());event_law(y,hist::all());
    tape::pushforward(a,hist::all());
    assert forall|i:int| 0<=i<hs.len() implies ({
        let h=#[trigger] hs[i];
        &&& lo(h)<=hist::law(bs,1,eq_to(h))*hist::law(cs,1,hist::all())
        &&& lo(h)<=hist::law(cs,1,eq_to(h))*hist::law(bs,1,hist::all())
    }) by {
        let h=hs[i];
        if !h.1 {
            assert(hs.contains(h));
            bounded_label(l,depth,h);closed_atom(l,depth,h);closed_atom(r,depth,h);
            let singleton=eq_to(h);col_law(x,h);col_law(y,h);
            event_law(x,singleton);event_law(y,singleton);
            assert(tape::column(a)(h)==tape::column(x)(h));
            assert(tape::event(x,singleton)==tape::column(x)(h));
            assert(hist::law(bs,1,singleton)==tape::column(a)(h));
            assert(hist::law(cs,1,singleton)==tape::column(b)(h));
        }
    }
    let f=best(l,r);let ft=|v:View<P>|f(v.0);
    partial(hs,bs,cs,lo,ft);event_law(x,ft);event_law(y,ft);
    mapped(l,tag,ft);mapped(r,tag,ft);
    assert((|v:Seq<P>|ft(tag(v))) =~= f);
    exact(l,r,f);
}
pub open spec fn checked<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    xs:Seq<tape::Tape<S,C>>,depth:nat)->tape::Samples<View<j::Round<P>>> {
    xs.map(|_,x:tape::Tape<S,C>|(if x.weight==0 {(seq![],false)}
        else {truncated(w,e,f,x.state,seq![],x.coins,depth)},x.weight))
}
proof fn checked_law<S,C,P,U,A>(w:j::World<S,C,P,U,A>,e:j::Env<P,U>,f:j::Host<P,A>,
    xs:Seq<tape::Tape<S,C>>,depth:nat)
    ensures checked(w,e,f,xs,depth)==map(tape::samples(w,e,f,xs),cut_at(depth)),
{
    let a=checked(w,e,f,xs,depth);let b=map(tape::samples(w,e,f,xs),cut_at(depth));
    assert(a =~= b) by {
        assert forall|i:int| 0<=i<xs.len() implies #[trigger] a[i]==b[i] by {
            let x=xs[i];if x.weight>0 {correct(w,e,f,x.state,seq![],x.coins,depth);}
        }
    }
}
pub proof fn application<S,R,C,T,P,U,A>(left:j::World<S,C,P,U,A>,right:j::World<R,T,P,U,A>,
    e:j::Env<P,U>,f:j::Host<P,A>,lc:Seq<tape::Tape<S,C>>,rc:Seq<tape::Tape<R,T>>,depth:nat)
    ensures ({
        let a=checked(left,e,f,lc,depth);let b=checked(right,e,f,rc,depth);
        let full=common(tape::samples(left,e,f,lc),tape::samples(right,e,f,rc));
        hist::named(tape::labels(a),stopped_credit(a,b),hist::all())<=full<=common(a,b)
    }),
{
    checked_law(left,e,f,lc,depth);checked_law(right,e,f,rc,depth);
    interval(tape::samples(left,e,f,lc),tape::samples(right,e,f,rc),depth);
}
}
