// Finite complete-law bounds carry to a stopped public transcript with the same denominator.
pub mod stopped_public_law {
use super::*;
use stopped_public_observer::{Item,Cut,Rule,cut,follows,realized};
verus! {
pub open spec fn yes<T>(xs:Law<T>,f:spec_fn(T)->bool)->nat {expectation(xs,|t:T|if f(t){1nat}else{0nat})}
pub open spec fn bounds(a:nat,b:nat,w:nat,c:nat)->bool{a<=w && b<=w && a<=b+c && b<=a+c}
pub open spec fn covered<T>(l:Law<T>,r:Law<T>,w:nat,c:nat)->bool {
    weight(l)==w && weight(r)==w && forall|f:spec_fn(T)->bool| #[trigger]bounds(yes(l,f),yes(r,f),w,c)
}
pub proof fn test<T,U>(xs:Law<T>,g:spec_fn(T)->U,f:spec_fn(U)->bool)
    ensures yes(pushforward(xs,g),f)==yes(xs,|t:T|f(g(t))),weight(pushforward(xs,g))==weight(xs),
{
    let event=|u:U|if f(u){1nat}else{0nat};weighted_push(xs,g,event);
    let pre=|t:T|f(g(t));
    assert((|t:T|event(g(t))) =~= (|t:T|if pre(t){1nat}else{0nat}));
    assert(yes(pushforward(xs,g),f)==expectation(pushforward(xs,g),event));
    assert(yes(xs,pre)==expectation(xs,|t:T|event(g(t))));
}
pub proof fn transfer<T,U>(l:Law<T>,r:Law<T>,w:nat,c:nat,g:spec_fn(T)->U)
    requires covered(l,r,w,c),ensures covered(pushforward(l,g),pushforward(r,g),w,c),
{
    let a=pushforward(l,g);let b=pushforward(r,g);
    assert forall|f:spec_fn(U)->bool| #[trigger]bounds(yes(a,f),yes(b,f),w,c) by{
        test(l,g,f);test(r,g,f);
        let pre=|t:T|f(g(t));assert(bounds(yes(l,pre),yes(r,pre),w,c));
    }
    test(l,g,|_:U|true);test(r,g,|_:U|true);
}
pub open spec fn observe<K,X,E>(public:spec_fn(X)->Seq<Item<E>>,r:Rule<K,E>)->spec_fn((K,X))->(K,Cut<E>){
    |x:(K,X)|(x.0,cut(x.0,r,public(x.1)))
}
pub proof fn selected_test<K,X,E>(left:Law<(K,X)>,right:Law<(K,X)>,public:spec_fn(X)->Seq<Item<E>>,r:Rule<K,E>,
    f:spec_fn((K,Cut<E>))->bool,w:nat,c:nat)
    requires weight(left)==w,weight(right)==w,
        bounds(yes(left,|x:(K,X)|f(observe(public,r)(x))),yes(right,|x:(K,X)|f(observe(public,r)(x))),w,c),
    ensures ({let a=pushforward(left,observe(public,r));let b=pushforward(right,observe(public,r));
        let x=yes(a,f);let y=yes(b,f);
        &&& weight(a)==w && weight(b)==w && bounds(x,y,w,c)
        &&& (w-x) as nat+y<=w+c && (w-y) as nat+x<=w+c}),
{test(left,observe(public,r),f);test(right,observe(public,r),f);}
pub proof fn seeded<K,X,E>(left:Law<(K,X)>,right:Law<(K,X)>,public:spec_fn(X)->Seq<Item<E>>,r:Rule<K,E>,w:nat,c:nat)
    requires covered(left,right,w,c),
    ensures covered(pushforward(left,observe(public,r)),pushforward(right,observe(public,r)),w,c),
{transfer(left,right,w,c,observe(public,r));}

pub open spec fn block<K,X>(k:K,m:nat,xs:Law<X>)->Law<(K,X)> {
    xs.map(|_:int,row:(X,nat)|((k,row.0),m*row.1))
}
pub open spec fn product<K,X>(keys:Law<K>,xs:Law<X>)->Law<(K,X)> decreases keys.len(){
    if keys.len()==0{Seq::empty()}else{let(k,m)=keys.last();product(keys.drop_last(),xs)+block(k,m,xs)}
}
proof fn append<T>(a:Law<T>,b:Law<T>,p:spec_fn(T)->nat)
    ensures expectation(a+b,p)==expectation(a,p)+expectation(b,p),weight(a+b)==weight(a)+weight(b),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);}else{append(a,b.drop_last(),p);assert((a+b).drop_last() =~= a+b.drop_last());assert((a+b).last()==b.last());}
}
proof fn scaled<K,X>(k:K,m:nat,xs:Law<X>,f:spec_fn((K,X))->bool)
    ensures yes(block(k,m,xs),f)==m*yes(xs,|x:X|f((k,x))),weight(block(k,m,xs))==m*weight(xs),decreases xs.len(),
{
    let b=block(k,m,xs);let g=|x:X|f((k,x));let val=|x:X|if g(x){1nat}else{0nat};
    if xs.len()>0{let p=xs.drop_last();let (x,v)=xs.last();scaled(k,m,p,f);
        assert(b.drop_last() =~= block(k,m,p));assert(b.last()==((k,x),m*v));
        assert(yes(b,f)==yes(block(k,m,p),f)+(m*v)*val(x));
        assert(m*yes(xs,g)==m*yes(p,g)+(m*v)*val(x)) by(nonlinear_arith) requires yes(xs,g)==yes(p,g)+v*val(x);
        assert(m*weight(xs)==m*weight(p)+m*v) by(nonlinear_arith) requires weight(xs)==weight(p)+v;
    }else{assert(b.len()==0);assert(m*0nat==0) by(nonlinear_arith);}
}
proof fn seed_test<K,X>(keys:Law<K>,l:Law<X>,r:Law<X>,w:nat,c:nat,f:spec_fn((K,X))->bool)
    requires covered(l,r,w,c),
    ensures ({let a=product(keys,l);let b=product(keys,r);let v=weight(keys)*w;
        &&& weight(a)==v && weight(b)==v && bounds(yes(a,f),yes(b,f),v,weight(keys)*c)}),decreases keys.len(),
{
    let event=|x:(K,X)|if f(x){1nat}else{0nat};
    if keys.len()>0 {let prev=keys.drop_last();let (k,m)=keys.last();let lp=product(prev,l);let rp=product(prev,r);
        let g=|x:X|f((k,x));let a=yes(l,g);let b=yes(r,g);let t=weight(prev);
        seed_test(prev,l,r,w,c,f);scaled(k,m,l,f);scaled(k,m,r,f);
        append(lp,block(k,m,l),event);append(rp,block(k,m,r),event);
        assert(bounds(a,b,w,c));
        assert(weight(keys)*w==t*w+m*w && weight(keys)*c==t*c+m*c) by(nonlinear_arith) requires weight(keys)==t+m;
        assert(m*a<=m*w && m*b<=m*w && m*a<=m*b+m*c && m*b<=m*a+m*c) by(nonlinear_arith) requires bounds(a,b,w,c);
    }else{assert(weight(keys)==0);assert(0nat*w==0 && 0nat*c==0) by(nonlinear_arith);}
}
pub proof fn independent<K,X,E>(keys:Law<K>,l:Law<X>,r:Law<X>,public:spec_fn(X)->Seq<Item<E>>,rule:Rule<K,E>,w:nat,c:nat)
    requires covered(l,r,w,c),
    ensures ({let a=product(keys,l);let b=product(keys,r);let d=weight(keys)*w;let cost=weight(keys)*c;
        &&& covered(a,b,d,cost) && covered(pushforward(a,observe(public,rule)),pushforward(b,observe(public,rule)),d,cost)}),
{
    let a=product(keys,l);let b=product(keys,r);let d=weight(keys)*w;let cost=weight(keys)*c;
    assert forall|f:spec_fn((K,X))->bool| #[trigger]bounds(yes(a,f),yes(b,f),d,cost) by {seed_test(keys,l,r,w,c,f);}
    seed_test(keys,l,r,w,c,|_:(K,X)|true);seeded(a,b,public,rule,d,cost);
}

pub open spec fn expand<T,E>(xs:Seq<T>,emit:spec_fn(Seq<T>,T)->Seq<Item<E>>)->Seq<Item<E>> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{expand(xs.drop_last(),emit)+emit(xs.drop_last(),xs.last())}
}
pub proof fn expanding<T,E>(xs:Seq<T>,emit:spec_fn(Seq<T>,T)->Seq<Item<E>>,k:int)
    requires 0<=k<=xs.len(),
    ensures ({let a=expand(xs.take(k),emit);let b=expand(xs,emit);a.len()<=b.len() && b.take(a.len() as int)==a}),decreases xs.len(),
{
    if k==xs.len(){assert(xs.take(k) =~= xs);let all=expand(xs,emit);assert(all.take(all.len() as int) =~= all);}
    else{let p=xs.drop_last();expanding(p,emit,k);assert(p.take(k) =~= xs.take(k));
        let a=expand(xs.take(k),emit);let s=expand(p,emit);
        assert((s+emit(p,xs.last())).take(a.len() as int) =~= s.take(a.len() as int));}
}
pub type Transcript<V,P>=(Seq<V>,History<P>);
pub type Prelude<V,E>=spec_fn(Seq<V>,V)->Seq<Item<E>>;
pub type Feed<V,P,E>=spec_fn(Seq<V>,HostHistory<P>,(Bytes,P))->Seq<Item<E>>;
pub open spec fn host_stream<V,P,E>(t:Transcript<V,P>,pre:Prelude<V,E>,feed:Feed<V,P,E>)->Seq<Item<E>>{
    expand(t.0,pre)+expand(host_history(t.1),|prior:HostHistory<P>,now:(Bytes,P)|feed(t.0,prior,now))
}
pub proof fn host_prefix<V,P,E>(p:Seq<V>,xs:History<P>,ys:History<P>,n:int,pre:Prelude<V,E>,feed:Feed<V,P,E>)
    requires 0<=n<=xs.len(),n<=ys.len(),host_history(xs).take(n)==host_history(ys).take(n),
    ensures ({let a=host_stream((p,xs.take(n)),pre,feed);let b=host_stream((p,ys.take(n)),pre,feed);
        let full=host_stream((p,ys),pre,feed);a==b && a.len()<=full.len() && full.take(a.len() as int)==a}),
{
    assert(host_history(xs.take(n)) =~= host_history(xs).take(n));assert(host_history(ys.take(n)) =~= host_history(ys).take(n));
    let g=|prior:HostHistory<P>,now:(Bytes,P)|feed(p,prior,now);expanding(host_history(ys),g,n);
    let b=expand(host_history(ys).take(n),g);let all=expand(host_history(ys),g);let z=expand(p,pre);
    assert((z+all).take((z+b).len() as int) =~= z+b);
}
pub proof fn application<K,V,P,E>(l:Law<(K,Transcript<V,P>)>,r:Law<(K,Transcript<V,P>)>,pre:Prelude<V,E>,feed:Feed<V,P,E>,
    rule:Rule<K,E>,w:nat,c:nat)
    requires covered(l,r,w,c),
    ensures ({let publ=|t:Transcript<V,P>|host_stream(t,pre,feed);
        covered(pushforward(l,observe(publ,rule)),pushforward(r,observe(publ,rule)),w,c)}),
{seeded(l,r,|t:Transcript<V,P>|host_stream(t,pre,feed),rule,w,c);}

// The original scheduler and environment consume their normal feedback through the entire trial.
// Reading an output prefix below never replaces either callback.
pub open spec fn executed<K,V,S,C,P,U,A>(world:World<S,C,P,U,A>,rows:Law<(K,Seq<V>,Trial<S,C,P,U,A>)>)->Law<(K,Transcript<V,P>)>{
    pushforward(rows,|z:(K,Seq<V>,Trial<S,C,P,U,A>)|(z.0,(z.1,run(world,z.2.env,z.2.host,z.2.state,Seq::empty(),z.2.tape))))
}
pub proof fn trials<K,V,P,E,L,R,C,D,U,A>(lw:World<L,C,P,U,A>,rw:World<R,D,P,U,A>,
    ls:Law<(K,Seq<V>,Trial<L,C,P,U,A>)>,rs:Law<(K,Seq<V>,Trial<R,D,P,U,A>)>,
    pre:Prelude<V,E>,feed:Feed<V,P,E>,rule:Rule<K,E>,w:nat,c:nat)
    requires covered(executed(lw,ls),executed(rw,rs),w,c),
    ensures ({let see=observe(|t:Transcript<V,P>|host_stream(t,pre,feed),rule);
        covered(pushforward(executed(lw,ls),see),pushforward(executed(rw,rs),see),w,c)}),
{application(executed(lw,ls),executed(rw,rs),pre,feed,rule,w,c);}

// The two presentations share a weighted latent population. After the stopping decision their
// future actions, I/O and total run lengths can differ. Unreached zero-weight rows do not enter a vote.
pub proof fn active_vote<X,K,E>(xs:Law<X>,seed:spec_fn(X)->K,base:spec_fn(X)->Seq<Item<E>>,active:spec_fn(X)->Seq<Item<E>>,
    rule:Rule<K,E>,f:spec_fn((K,Cut<E>))->bool)
    requires forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> follows(seed(xs[i].0),rule,base(xs[i].0),active(xs[i].0)),
    ensures ({let a=|x:X|(seed(x),cut(seed(x),rule,base(x)));let b=|x:X|(seed(x),cut(seed(x),rule,active(x)));
        yes(pushforward(xs,a),f)==yes(pushforward(xs,b),f)}),decreases xs.len(),
{
    let a=|x:X|(seed(x),cut(seed(x),rule,base(x)));let b=|x:X|(seed(x),cut(seed(x),rule,active(x)));
    test(xs,a,f);test(xs,b,f);
    if xs.len()>0{let p=xs.drop_last();let (x,m)=xs.last();assert(xs[xs.len()-1]==xs.last());
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies follows(seed(p[i].0),rule,base(p[i].0),active(p[i].0))
            by {assert(p[i]==xs[i]);}
        active_vote(p,seed,base,active,rule,f);test(p,a,f);test(p,b,f);
        if m>0{realized(seed(x),rule,base(x),active(x));}
    }
}
pub open spec fn tagged<X,K,E>(seed:spec_fn(X)->K,io:spec_fn(X)->Seq<Item<E>>)->spec_fn(X)->(K,Seq<Item<E>>){
    |x:X|(seed(x),io(x))
}
pub open spec fn stopped<X,K,E>(seed:spec_fn(X)->K,io:spec_fn(X)->Seq<Item<E>>,r:Rule<K,E>)->spec_fn(X)->(K,Cut<E>){
    |x:X|(seed(x),cut(seed(x),r,io(x)))
}
proof fn lift_active<T,K,E>(xs:Law<T>,key:spec_fn(T)->K,base:spec_fn(T)->Seq<Item<E>>,active:spec_fn(T)->Seq<Item<E>>,
    rule:Rule<K,E>,f:spec_fn((K,Cut<E>))->bool)
    requires forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> follows(key(xs[i].0),rule,base(xs[i].0),active(xs[i].0)),
    ensures ({let full=pushforward(xs,tagged(key,base));let result=pushforward(xs,stopped(key,active,rule));
        let lift=|z:(K,Seq<Item<E>>)|f((z.0,cut(z.0,rule,z.1)));
        &&& yes(result,f)==yes(full,lift) && weight(result)==weight(full)}),
{
    let lift=|z:(K,Seq<Item<E>>)|f((z.0,cut(z.0,rule,z.1)));let full=tagged(key,base);
    test(xs,full,lift);test(xs,stopped(key,base,rule),f);test(xs,stopped(key,active,rule),f);
    active_vote(xs,key,base,active,rule,f);
    assert((|x:T|lift(full(x))) =~= (|x:T|f(stopped(key,base,rule)(x))));
}
// The passive baseline, its active continuation and its seed all refer to each arm's own ticket.
pub proof fn active<K,E,L,R>(ls:Law<L>,rs:Law<R>,kl:spec_fn(L)->K,kr:spec_fn(R)->K,rule:Rule<K,E>,
    lb:spec_fn(L)->Seq<Item<E>>,rb:spec_fn(R)->Seq<Item<E>>,la:spec_fn(L)->Seq<Item<E>>,ra:spec_fn(R)->Seq<Item<E>>,w:nat,c:nat)
    requires covered(pushforward(ls,tagged(kl,lb)),pushforward(rs,tagged(kr,rb)),w,c),
        forall|i:int|0<=i<ls.len() && (#[trigger]ls[i]).1>0 ==> follows(kl(ls[i].0),rule,lb(ls[i].0),la(ls[i].0)),
        forall|i:int|0<=i<rs.len() && (#[trigger]rs[i]).1>0 ==> follows(kr(rs[i].0),rule,rb(rs[i].0),ra(rs[i].0)),
    ensures covered(pushforward(ls,stopped(kl,la,rule)),pushforward(rs,stopped(kr,ra,rule)),w,c),
{
    let a=pushforward(ls,stopped(kl,la,rule));let b=pushforward(rs,stopped(kr,ra,rule));
    let x=pushforward(ls,tagged(kl,lb));let y=pushforward(rs,tagged(kr,rb));
    assert forall|f:spec_fn((K,Cut<E>))->bool| #[trigger]bounds(yes(a,f),yes(b,f),w,c) by {
        let v=|z:(K,Seq<Item<E>>)|f((z.0,cut(z.0,rule,z.1)));
        lift_active(ls,kl,lb,la,rule,f);lift_active(rs,kr,rb,ra,rule,f);assert(bounds(yes(x,v),yes(y,v),w,c));
    }
    lift_active(ls,kl,lb,la,rule,|_:(K,Cut<E>)|true);lift_active(rs,kr,rb,ra,rule,|_:(K,Cut<E>)|true);
}

}
}
