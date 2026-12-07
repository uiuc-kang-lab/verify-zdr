//! Compare independently sampled worker transcripts under a single final observer.
use crate::{noise,product::rows as r,probability::Population,two,traffic as t};
use vstd::prelude::*;
#[path="integrals.rs"] pub mod integrals;
use self::integrals::{commute,gather};
verus! {
pub struct Worker {pub law:Population,pub choose:spec_fn(Views)->two::Following}
pub type Workers=Seq<Worker>;
pub type Rows=Seq<nat>;
pub type Views=Seq<two::View>;
pub type Test=spec_fn(Views)->bool;
pub type Values=spec_fn(Rows)->nat;
pub open spec fn value(b:bool)->nat {if b {1}else{0}}
pub open spec fn view<P:noise::Primitives>(w:Worker,h:Views,j:nat,b:bool)->two::View {
    let x=(w.choose)(h);two::project::<P>(two::start(w.law,x),x.policies,j,b)
}
pub open spec fn views<P:noise::Primitives>(s:Workers,j:Rows,b:bool)->Views decreases s.len() {
    if s.len()==0 {seq![]}else{let h=views::<P>(s.drop_last(),j.drop_last(),b);h.push(view::<P>(s.last(),h,j.last(),b))}
}
pub open spec fn fold(w:Worker,f:Values)->Values {|u:Rows|r::sum(w.law,|j:nat|f(u.push(j)))}
pub open spec fn integrate(s:Workers,f:Values)->nat decreases s.len() {
    if s.len()==0 {f(seq![])}else{
        integrate(s.drop_last(),fold(s.last(),f))
    }
}
pub proof fn unfold(s:Workers,f:Values)
    requires s.len()>0,ensures integrate(s,f)==integrate(s.drop_last(),fold(s.last(),f)),
{}
pub open spec fn endpoint<P:noise::Primitives>(s:Workers,test:Test,b:bool)->nat {
    integrate(s,|u:Rows|value(test(views::<P>(s,u,b))))
}
pub open spec fn allowed<P:noise::Primitives>(w:Worker,h:Views,f:two::Observe)->bool {
    let x=(w.choose)(h);two::valid::<P>(two::start(w.law,x),two::observing(x.policies,f))
}
pub open spec fn price<P:noise::Primitives>(w:Worker,h:Views,f:two::Observe)->nat {
    let x=(w.choose)(h);two::fee::<P>(two::start(w.law,x),two::observing(x.policies,f))
}
pub open spec fn following<P:noise::Primitives>(test:Test,w:Worker,j:nat)->Test {
    |h:Views|test(h.push(view::<P>(w,h,j,false)))
}
pub open spec fn finish(test:Test,h:Views)->two::Observe {|v:two::View|test(h.push(v))}
pub type Prices=spec_fn(Test)->nat;
pub open spec fn prices<P:noise::Primitives>(s:Workers)->Prices decreases s.len() {
    if s.len()==0 {|_:Test|0nat}else{
        let p=s.drop_last();let w=s.last();let prev=prices::<P>(p);
        |test:Test|r::sum(w.law,|j:nat|prev(following::<P>(test,w,j)))+
            integrate(p,|u:Rows|price::<P>(w,views::<P>(p,u,true),finish(test,views::<P>(p,u,true))))
    }
}
pub open spec fn cost<P:noise::Primitives>(s:Workers,test:Test)->nat {prices::<P>(s)(test)}
pub open spec fn good<P:noise::Primitives>(s:Workers)->bool {
    forall|i:int,h:Views,f:two::Observe|0<=i<s.len() ==> #[trigger] allowed::<P>(s[i],h,f)
}
pub proof fn pushed<P:noise::Primitives>(s:Workers,u:Rows,w:Worker,j:nat,b:bool)
    ensures views::<P>(s.push(w),u.push(j),b)==views::<P>(s,u,b).push(view::<P>(w,views::<P>(s,u,b),j,b)),
{assert(s.push(w).drop_last() =~= s);assert(u.push(j).drop_last() =~= u);}
pub proof fn one<P:noise::Primitives>(w:Worker,h:Views,f:two::Observe)
    requires allowed::<P>(w,h,f),
    ensures ({
        let n=|b:bool|r::sum(w.law,|j:nat|value(f(view::<P>(w,h,j,b))));
        t::dist(two::scale()*n(false),two::scale()*n(true))<=price::<P>(w,h,f)
    }),
{
    hide(r::sum);hide(r::run);hide(two::project);hide(two::fee);hide(two::valid);hide(two::scale);
    let x=(w.choose)(h);let start=two::start(w.law,x);let y=two::observing(x.policies,f);
    let n=|b:bool|r::sum(w.law,|j:nat|value(f(view::<P>(w,h,j,b))));
    let source=|b:bool|r::sum(w.law,|j:nat|if r::run::<P>(w.law,x.callers,y,j,b){1nat}else{0nat});
    assert forall|b:bool|#[trigger] n(b)==source(b) by {
        let a=|j:nat|value(f(view::<P>(w,h,j,b)));
        let g=|j:nat|if r::run::<P>(w.law,x.callers,y,j,b){1nat}else{0nat};
        assert(a =~= g) by {
            assert forall|j:nat|#[trigger] a(j)==g(j) by {
                two::captured::<P>(start,x.policies,j,b,f);
                assert(f(view::<P>(w,h,j,b))==r::run::<P>(w.law,x.callers,y,j,b));
            }
        }
    }
    two::single::<P>(start,y);
    assert(t::dist(two::scale()*source(false),two::scale()*source(true))<=price::<P>(w,h,f));
}
pub open spec fn point<P:noise::Primitives>(p:Workers,w:Worker,test:Test,u:Rows,j:nat,l:bool,b:bool)->nat {
    let h=views::<P>(p,u,l);value(test(h.push(view::<P>(w,h,j,b))))
}
pub open spec fn mixed<P:noise::Primitives>(p:Workers,w:Worker,test:Test,l:bool,b:bool)->nat {
    integrate(p,|u:Rows|r::sum(w.law,|j:nat|point::<P>(p,w,test,u,j,l,b)))
}
pub proof fn extend<P:noise::Primitives>(s:Workers,test:Test,b:bool)
    requires s.len()>0,
    ensures endpoint::<P>(s,test,b)==mixed::<P>(s.drop_last(),s.last(),test,b,b),
{
    let p=s.drop_last();let w=s.last();let eval=|u:Rows|value(test(views::<P>(s,u,b)));
    let flat=|u:Rows|r::sum(w.law,|j:nat|eval(u.push(j)));
    let product=|u:Rows|r::sum(w.law,|j:nat|point::<P>(p,w,test,u,j,b,b));
    assert(flat =~= product) by {
        assert forall|u:Rows|#[trigger] flat(u)==product(u) by {
            assert((|j:nat|eval(u.push(j))) =~= (|j:nat|point::<P>(p,w,test,u,j,b,b))) by {
                assert forall|j:nat|#[trigger] point::<P>(p,w,test,u,j,b,b)==eval(u.push(j)) by {
                    assert(p.push(w) =~= s);pushed::<P>(p,u,w,j,b);
                }
            }
        }
    }
    unfold(s,eval);assert(fold(w,eval) =~= flat);
    assert(endpoint::<P>(s,test,b)==integrate(p,flat));
}
pub proof fn flipped<P:noise::Primitives>(p:Workers,w:Worker,test:Test,l:bool)
    ensures mixed::<P>(p,w,test,l,false)==r::sum(w.law,
        |j:nat|endpoint::<P>(p,following::<P>(test,w,j),l)),
{
    hide(r::sum);hide(point);hide(integrate);
    let f=|u:Rows,j:nat|point::<P>(p,w,test,u,j,l,false);
    commute(p,w,f);
    let from=|u:Rows|r::sum(w.law,|j:nat|point::<P>(p,w,test,u,j,l,false));
    let to=|u:Rows|r::sum(w.law,|j:nat|f(u,j));
    assert(from =~= to) by {
        assert forall|u:Rows|#[trigger] from(u)==to(u) by {
            assert((|j:nat|point::<P>(p,w,test,u,j,l,false)) =~= (|j:nat|f(u,j)));
        }
    }
    let row=|j:nat|integrate(p,|u:Rows|f(u,j));
    assert(row =~= (|j:nat|endpoint::<P>(p,following::<P>(test,w,j),l))) by {
        assert forall|j:nat|#[trigger] row(j)==endpoint::<P>(p,following::<P>(test,w,j),l) by {
            reveal(point);assert((|u:Rows|f(u,j)) =~= (|u:Rows|value(following::<P>(test,w,j)(views::<P>(p,u,l)))));
        }
    }
}
pub proof fn comparison<P:noise::Primitives>(s:Workers,test:Test)
    requires good::<P>(s),
    ensures t::dist(two::scale()*endpoint::<P>(s,test,false),two::scale()*endpoint::<P>(s,test,true))<=cost::<P>(s,test),
    decreases s.len(),
{
    hide(two::scale);hide(price);hide(allowed);hide(view);hide(views);hide(r::sum);
    if s.len()==0 {assert(views::<P>(s,seq![],false)==views::<P>(s,seq![],true)) by {reveal(views);}}
    else {
        let p=s.drop_last();let w=s.last();let k=two::scale();
        let q=|j:nat|following::<P>(test,w,j);
        let l=|j:nat|endpoint::<P>(p,q(j),false);let m=|j:nat|endpoint::<P>(p,q(j),true);
        let prev=|j:nat|cost::<P>(p,q(j));
        assert(good::<P>(p)) by {
            assert forall|i:int,h:Views,f:two::Observe|0<=i<p.len() implies #[trigger] allowed::<P>(p[i],h,f)
                by {assert(p[i]==s[i]);}
        }
        assert forall|j:nat|t::dist(k*l(j),k*m(j))<=#[trigger] prev(j) by {comparison::<P>(p,q(j));}
        r::collect(w.law,l,m,prev,k);
        flipped::<P>(p,w,test,false);flipped::<P>(p,w,test,true);

        let last_test=|u:Rows|finish(test,views::<P>(p,u,true));
        let col=|u:Rows,b:bool|r::sum(w.law,|j:nat|point::<P>(p,w,test,u,j,true,b));
        let fee=|u:Rows|price::<P>(w,views::<P>(p,u,true),last_test(u));
        assert forall|u:Rows|t::dist(k*col(u,false),k*col(u,true))<=#[trigger] fee(u) by {
            assert(allowed::<P>(s[s.len()-1],views::<P>(p,u,true),last_test(u)));one::<P>(w,views::<P>(p,u,true),last_test(u));
            assert forall|b:bool|#[trigger] col(u,b)==r::sum(w.law,|j:nat|value(last_test(u)(view::<P>(w,views::<P>(p,u,true),j,b)))) by {
                assert((|j:nat|point::<P>(p,w,test,u,j,true,b)) =~= (|j:nat|value(last_test(u)(view::<P>(w,views::<P>(p,u,true),j,b)))));
            }
        }
        gather(p,|u:Rows|col(u,false),|u:Rows|col(u,true),fee,k);
        extend::<P>(s,test,false);extend::<P>(s,test,true);
        let mid=k*mixed::<P>(p,w,test,true,false);
        assert forall|b:bool|#[trigger] mixed::<P>(p,w,test,b,false)==r::sum(w.law,
            |j:nat|endpoint::<P>(p,q(j),b)) by {
            assert((|j:nat|endpoint::<P>(p,q(j),b)) =~= (|j:nat|endpoint::<P>(p,following::<P>(test,w,j),b)));
            flipped::<P>(p,w,test,b);
        }
        assert forall|b:bool|#[trigger] mixed::<P>(p,w,test,true,b)==integrate(p,|u:Rows|col(u,b)) by {
            assert((|u:Rows|col(u,b)) =~= (|u:Rows|r::sum(w.law,|j:nat|point::<P>(p,w,test,u,j,true,b))));
        }
        assert((|j:nat|endpoint::<P>(p,q(j),false)) =~= l);
        assert((|j:nat|endpoint::<P>(p,q(j),true)) =~= m);
        assert(t::dist(k*endpoint::<P>(s,test,false),mid)<=r::sum(w.law,prev));
        assert(t::dist(mid,k*endpoint::<P>(s,test,true))<=integrate(p,fee));
        assert(t::dist(k*endpoint::<P>(s,test,false),k*endpoint::<P>(s,test,true))<=
            r::sum(w.law,prev)+integrate(p,fee));
        assert(prev =~= (|j:nat|cost::<P>(p,following::<P>(test,w,j))));
        assert(fee =~= (|u:Rows|price::<P>(w,views::<P>(p,u,true),finish(test,views::<P>(p,u,true)))));
        let prices=prices::<P>(p);
        assert((|j:nat|prices(following::<P>(test,w,j))) =~= prev);
        assert(cost::<P>(s,test)==r::sum(w.law,prev)+integrate(p,fee));

    }
}
}
