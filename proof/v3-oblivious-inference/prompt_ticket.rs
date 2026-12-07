//! One private-input guess can drive every deterministic preparation step.
use crate::joint as j;
use vstd::prelude::*;

verus! {

// Letters are (width, ordinal among scalars of this width). Width 3 skips
// the surrogate range in the executable decoder.
pub type Letter=(nat,nat);
pub open spec fn alphabet(w:nat)->nat {
    if w==1 {128} else if w==2 {1920} else if w==3 {61440}
    else if w==4 {1048576} else {0}
}
pub open spec fn size(n:nat)->nat decreases n {
    1 + (if n>=1 {128*size((n-1) as nat)} else {0})
      + (if n>=2 {1920*size((n-2) as nat)} else {0})
      + (if n>=3 {61440*size((n-3) as nat)} else {0})
      + (if n>=4 {1048576*size((n-4) as nat)} else {0})
}
pub open spec fn block(n:nat,w:nat)->nat {
    if 1<=w<=4 && w<=n {alphabet(w)*size((n-w) as nat)} else {0}
}
pub open spec fn base(n:nat,w:nat)->nat {
    1+(if w>1 {block(n,1)} else {0})+(if w>2 {block(n,2)} else {0})
      +(if w>3 {block(n,3)} else {0})
}
pub open spec fn valid(n:nat,s:Seq<Letter>)->bool decreases s.len() {
    s.len()==0 || (1<=s.first().0<=n && s.first().1<alphabet(s.first().0) &&
        valid((n-s.first().0) as nat,s.drop_first()))
}
pub open spec fn rank(n:nat,s:Seq<Letter>)->nat decreases s.len() {
    if s.len()==0 {0} else {
        let (w,i)=s.first();let m=(n-w) as nat;
        base(n,w)+i*size(m)+rank(m,s.drop_first())
    }
}
proof fn interval(n:nat,w:nat,i:nat,r:nat)
    requires 1<=w<=n, i<alphabet(w),r<size((n-w) as nat),
    ensures ({
        let x=base(n,w)+i*size((n-w) as nat)+r;
        &&& 0<base(n,w)<=x<base(n,w)+block(n,w)<=size(n)
    }),
{
    let m=size((n-w) as nat);
    assert(i*m+r<alphabet(w)*m) by(nonlinear_arith) requires r<m,i<alphabet(w);
    reveal(size);
}
pub proof fn bounded(n:nat,s:Seq<Letter>)
    requires valid(n,s), ensures rank(n,s)<size(n), decreases s.len(),
{
    if s.len()>0 {
        let (w,i)=s.first();let m=(n-w) as nat;
        bounded(m,s.drop_first());interval(n,w,i,rank(m,s.drop_first()));
    } else {reveal(size);}
}
proof fn ordered(n:nat,w:nat,v:nat)
    requires 1<=w<v<=4,
    ensures base(n,w)+block(n,w)<=base(n,v),
{
    if w==1 {} else if w==2 {} else {assert(w==3 && v==4);}
}

proof fn first_interval(n:nat,s:Seq<Letter>)
    requires valid(n,s), s.len()>0,
    ensures 1<=s.first().0<=4,
        rank((n-s.first().0) as nat,s.drop_first())<size((n-s.first().0) as nat),
        0<base(n,s.first().0)<=rank(n,s)<base(n,s.first().0)+block(n,s.first().0),
{
    let (w,i)=s.first();
    let m=(n-w) as nat;
    bounded(m,s.drop_first());
    interval(n,w,i,rank(m,s.drop_first()));
}

#[verifier::rlimit(30)]
pub proof fn unique(n:nat,a:Seq<Letter>,b:Seq<Letter>)
    requires valid(n,a),valid(n,b),rank(n,a)==rank(n,b),
    ensures a==b, decreases a.len(),
{
    if a.len()>0 || b.len()>0 {
        if a.len()>0 {first_interval(n,a);}
        if b.len()>0 {first_interval(n,b);}
        assert(a.len()>0 && b.len()>0);
        let (x,i)=a.first();let (y,k)=b.first();
        assert(1<=x<=4 && 1<=y<=4);
        if x<y {ordered(n,x,y);} else if y<x {ordered(n,y,x);}
        assert(x==y);
        let m=(n-x) as nat;let z=size(m);let h=rank(m,a.drop_first());let g=rank(m,b.drop_first());
        let offset=(i*z+h) as int;
        assert(offset==k*z+g);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(offset,z as int,i as int,h as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(offset,z as int,k as int,g as int);
        assert(i==k && h==g);
        unique(m,a.drop_first(),b.drop_first());
        assert(a =~= seq![a.first()]+a.drop_first());
        assert(b =~= seq![b.first()]+b.drop_first());
    } else {assert(a =~= b);}
}

// Simulate the native projection from a guessed initial state. The driver
// can use only the current public host action and the legal base publication.
pub type Step<X,A,O,V>=spec_fn(X,A,O)->(X,V);
pub open spec fn propose<M,X,A,T,D>(p:j::Propose<M,A,T,D>)->j::Propose<(M,X),A,T,D> {
    |s:(M,X),a:A,t:T| p(s.0,a,t)
}
pub open spec fn publish<M,X,A,D,L,T,O,V>(p:j::Publish<M,A,D,L,T,O>,step:Step<X,A,O,V>)
    ->j::Publish<(M,X),A,D,L,T,(O,V)> {
    |s:(M,X),a:A,d:D,l:L,t:T| {
        let (m,o)=p(s.0,a,d,l,t);
        let (x,v)=step(s.1,a,o);
        ((m,x),(o,v))
    }
}

pub open spec fn residual<S,C,Z,R,X,A,O,U,V>(w:j::World<S,C,(O,V),U,A>,base:j::World<Z,R,O,U,A>,
    e:j::Env<(O,V),U>,f:j::Host<(O,V),A>,s:S,z:Z,x:X,step:Step<X,A,O,V>,
    h:j::History<(O,V)>,lc:Seq<C>,rc:Seq<R>)->bool decreases lc.len(),
{
    if e(h).is_none() {true} else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
        let cmd=e(h).unwrap();let a=f(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,f,s,h,cmd,lc[0]);
        let (z1,o,private)=base(z,cmd.0,a,rc[0]);
        let predicted=step(x,a,o);
        row.public==(o,predicted.1) && private==row.private &&
        residual(w,base,e,f,next,z1,predicted.0,step,h.push(row),lc.skip(1),rc.skip(1))
    }
}

pub proof fn replay<S,C,F,M,K,T,X,A,O,U,V,D,L>(w:j::World<S,C,(O,V),U,A>,
    p:j::Propose<M,A,T,D>,fun:j::Functionality<F,U,A,D,K,L>,b:j::Publish<M,A,D,L,T,O>,
    e:j::Env<(O,V),U>,f:j::Host<(O,V),A>,s:S,fs:F,ms:M,x:X,step:Step<X,A,O,V>,
    h:j::History<(O,V)>,lc:Seq<C>,rc:Seq<(K,T)>)
    requires residual(w,j::ideal(p,fun,b),e,f,s,(fs,ms),x,step,h,lc,rc),
    ensures j::run(w,e,f,s,h,lc)==j::run(j::ideal(propose(p),fun,publish(b,step)),e,f,(fs,(ms,x)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 {
        if let Some(cmd)=e(h) {
            let a=f(j::host_history(h),cmd.1);
            let (next,row)=j::advance(w,f,s,h,cmd,lc[0]);
            let z=j::ideal(p,fun,b)((fs,ms),cmd.0,a,rc[0]).0;
            replay(w,p,fun,b,e,f,next,z.0,z.1,step(x,a,row.public.0).0,step,h.push(row),lc.skip(1),rc.skip(1));
        }
    }
}

pub open spec fn decode(n:nat,ticket:nat)->Seq<Letter> {
    if exists|s:Seq<Letter>| valid(n,s) && #[trigger] rank(n,s)==ticket {
        choose|s:Seq<Letter>| valid(n,s) && #[trigger] rank(n,s)==ticket
    } else {Seq::empty()}
}

// None represents a bounded malformed read after ordinary validation. All
// such reads have one rejection record. Other observations retain the
// original bytes unless separately shown to factor through this projection.
pub open spec fn record_ticket(n:nat,text:Option<Seq<Letter>>)->nat {
    match text {Some(s)=>rank(n,s),None=>size(n)}
}
pub open spec fn record_choice(n:nat,t:nat)->Option<Seq<Letter>> {
    if t==size(n) {None} else {Some(decode(n,t))}
}
pub proof fn record_match<R>(n:nat,text:Option<Seq<Letter>>,record:spec_fn(Option<Seq<Letter>>)->R)
    requires text matches Some(s) ==> valid(n,s),
    ensures record_ticket(n,text)<size(n)+1,
        record(record_choice(n,record_ticket(n,text)))==record(text),
{
    if let Some(s)=text {
        bounded(n,s);
        let t=rank(n,s);
        assert(exists|a:Seq<Letter>| valid(n,a) && #[trigger] rank(n,a)==t);
        unique(n,s,decode(n,t));
    }
}

// The real prompt names a witness ticket only in the proof. The publisher
// is initialized from its independent ticket, with no private input channel.
pub proof fn bounded_prompt_replay<S,C,F,M,K,T,X,A,O,U,V,D,L>(w:j::World<S,C,(O,V),U,A>,
    p:j::Propose<M,A,T,D>,fun:j::Functionality<F,U,A,D,K,L>,b:j::Publish<M,A,D,L,T,O>,
    e:j::Env<(O,V),U>,f:j::Host<(O,V),A>,s:S,fs:F,ms:M,init:spec_fn(Seq<Letter>)->X,
    text:Seq<Letter>,limit:nat,step:Step<X,A,O,V>,lc:Seq<C>,rc:Seq<(K,T)>)
    requires valid(limit,text),
        residual(w,j::ideal(p,fun,b),e,f,s,(fs,ms),init(text),step,Seq::empty(),lc,rc),
    ensures rank(limit,text)<size(limit),
        j::run(w,e,f,s,Seq::empty(),lc)==j::run(j::ideal(propose(p),fun,publish(b,step)),e,f,
            (fs,(ms,init(decode(limit,rank(limit,text))))),Seq::empty(),rc),
{
    bounded(limit,text);
    let t=rank(limit,text);
    assert(exists|s:Seq<Letter>| valid(limit,s) && #[trigger] rank(limit,s)==t);
    unique(limit,text,decode(limit,t));
    replay(w,p,fun,b,e,f,s,fs,ms,init(text),step,Seq::empty(),lc,rc);
}
}
