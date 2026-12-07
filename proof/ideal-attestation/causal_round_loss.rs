include!("causal_trial_sampling.rs");

pub mod round_loss {
use super::*;
use causal_coin_tree::{Tape, fair, fair_support};
use finite_oracle::power;
use trial_sampling::{Sampling, Observer, Policy, Horizon, pairs, coupled, tickets, ticket_sum};
verus! {

pub enum Cursor<S,R,P> {
    Matched(S,R,History<P>),
    Halted,
    Different(Difference),
}

pub open spec fn next<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    env:Env<P,U>,host:Host<P,A>,cursor:Cursor<S,R,P>,coins:(C,T))->Cursor<S,R,P> {
    match cursor {
        Cursor::Matched(s,r,h) => match env(h) {
            None => Cursor::Halted,
            Some(cmd) => {
                let (sn,x)=advance(left,host,s,h,cmd,coins.0);
                let (rn,y)=advance(right,host,r,h,cmd,coins.1);
                if x.public!=y.public {Cursor::Different(Difference::Public)}
                else if x.private!=y.private {Cursor::Different(Difference::Private)}
                else { Cursor::Matched(sn,rn,h.push(x)) }
            },
        },
        old => old,
    }
}
pub open spec fn walk<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    env:Env<P,U>,host:Host<P,A>,start:Cursor<S,R,P>,tape:Seq<(C,T)>)->Cursor<S,R,P>
    decreases tape.len(),
{
    if tape.len()==0 {start} else {
        walk(left,right,env,host,next(left,right,env,host,start,tape[0]),tape.skip(1))
    }
}
pub open spec fn reason<S,R,P>(c:Cursor<S,R,P>)->Option<Difference> {
    match c {Cursor::Different(d)=>Some(d),_=>None}
}
pub open spec fn active<S,R,P,U>(c:Cursor<S,R,P>,env:Env<P,U>)->bool{
    match c{Cursor::Matched(_,_,h)=>env(h).is_some(),_=>false}
}
proof fn absorbed<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    env:Env<P,U>,host:Host<P,A>,c:Cursor<S,R,P>,t:Seq<(C,T)>)
    requires !(c is Matched),
    ensures walk(left,right,env,host,c,t)==c,
    decreases t.len(),
{if t.len()>0 {absorbed(left,right,env,host,c,t.skip(1));}}

proof fn original_first<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    env:Env<P,U>,host:Host<P,A>,s:S,r:R,h:History<P>,t:Seq<(C,T)>)
    ensures reason(walk(left,right,env,host,Cursor::Matched(s,r,h),t))
        ==first(left,right,env,host,s,r,h,t.map(|_:int,v:(C,T)|v.0),t.map(|_:int,v:(C,T)|v.1)),
    decreases t.len(),
{
    if t.len()>0 {
        let tail=t.skip(1);
        assert(t.map(|_:int,v:(C,T)|v.0).skip(1) =~= tail.map(|_:int,v:(C,T)|v.0));
        assert(t.map(|_:int,v:(C,T)|v.1).skip(1) =~= tail.map(|_:int,v:(C,T)|v.1));
        if let Some(cmd)=env(h) {
            let (sn,x)=advance(left,host,s,h,cmd,t[0].0);
            let (rn,y)=advance(right,host,r,h,cmd,t[0].1);
            if x.public!=y.public {absorbed(left,right,env,host,Cursor::Different(Difference::Public),tail);}
            else if x.private!=y.private {absorbed(left,right,env,host,Cursor::Different(Difference::Private),tail);}
            else {original_first(left,right,env,host,sn,rn,h.push(x),tail);}
        } else {absorbed(left,right,env,host,Cursor::Halted,tail);}
    }
}
proof fn append_step<S,R,C,T,P,U,A>(left:World<S,C,P,U,A>,right:World<R,T,P,U,A>,
    env:Env<P,U>,host:Host<P,A>,c:Cursor<S,R,P>,t:Seq<(C,T)>,coin:(C,T))
    ensures walk(left,right,env,host,c,t.push(coin))==next(left,right,env,host,walk(left,right,env,host,c,t),coin),
    decreases t.len(),
{
    if t.len()>0 {
        assert(t.push(coin).skip(1) =~= t.skip(1).push(coin));
        append_step(left,right,env,host,next(left,right,env,host,c,t[0]),t.skip(1),coin);
    } else { assert(t.push(coin).skip(1).len()==0); reveal_with_fuel(walk,2); }
}

// The current seed and complete past raw prefix determine both local states,
// the shared past visible to the environment, and whether another command is possible.
#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Arm<Z,S,R,C,T,P,U,A> {
    pub left:World<S,C,P,U,A>, pub right:World<R,T,P,U,A>,
    pub source:Sampling<Z,S,C>, pub game:Sampling<Z,R,T>,
    pub observer:Observer<Z,P,U,A>, pub mask:Policy<Z>, pub width:nat,
}
impl<Z,S,R,C,T,P,U,A> Arm<Z,S,R,C,T,P,U,A> {
    pub open spec fn pair(self,z:Z,k:nat,b:Tape)->Pair<S,R,C,T,P,U,A>{
        coupled(self.source,self.game,self.observer,self.mask,Horizon{rounds:k,bits_per_round:self.width},z,b)
    }
    pub open spec fn cursor(self,z:Z,k:nat,b:Tape)->Cursor<S,R,P>{
        let p=self.pair(z,k,b);
        walk(self.left,self.right,p.env,p.host,Cursor::Matched(p.left,p.right,Seq::empty()),p.tape)
    }
    pub proof fn new_block(self,z:Z,k:nat,old:Tape,block:Tape)
        requires old.len()==k*self.width,block.len()==self.width,
        ensures ({
            let p=self.pair(z,k+1,old+block);
            &&& self.cursor(z,k+1,old+block)==next(self.left,self.right,p.env,p.host,self.cursor(z,k,old),p.tape[k as int])
            &&& reason(self.cursor(z,k,old))==cause(self.left,self.right,self.pair(z,k,old))
        })
    {
        let oldp=self.pair(z,k,old);
        let whole=old+block;
        let p=self.pair(z,k+1,whole);
        let cut=old.len() as int;
        assert((k+1)*self.width==k*self.width+self.width) by(nonlinear_arith);
        assert(whole.take(cut) =~= old);
        causal_coin_tree::prefix((self.mask)(z),whole,cut);
        causal_coin_tree::inverse((self.mask)(z),old);
        causal_coin_tree::inverse((self.mask)(z),whole);
        let a=causal_coin_tree::transform((self.mask)(z),whole);
        let b=causal_coin_tree::transform((self.mask)(z),old);
        assert forall|i:int| 0<=i<k implies #[trigger] p.tape[i]==oldp.tape[i] by {
            let end=(i+1)*self.width as int;
            assert(0<=end<=cut) by(nonlinear_arith) requires 0<=i<k,0<=self.width,end==(i+1)*self.width, cut==k*self.width;
            assert(whole.take(end) =~= old.take(end));
            assert(a.take(end) =~= a.take(cut).take(end));
        }
        assert(p.tape =~= oldp.tape.push(p.tape[k as int]));
        append_step(self.left,self.right,p.env,p.host,Cursor::Matched(p.left,p.right,Seq::empty()),oldp.tape,p.tape[k as int]);
        original_first(self.left,self.right,oldp.env,oldp.host,oldp.left,oldp.right,Seq::empty(),oldp.tape);
    }
    pub open spec fn seen(self,z:Z,k:nat,b:Tape,d:Difference)->nat{
        if reason(self.cursor(z,k,b))==Some(d){1}else{0}
    }
    pub open spec fn live(self,z:Z,k:nat,b:Tape)->bool {
        active(self.cursor(z,k,b),(self.observer)(z).env)
    }
    pub open spec fn first_hits(self,z:Z,k:nat,prefix:Tape,d:Difference)->nat {
        expectation(fair(self.width),|block:Tape| self.seen(z,k+1,prefix+block,d))
    }
}

proof fn branch_sum(rows:Law<Tape>, f:spec_fn(Tape)->nat)
    ensures expectation(causal_coin_tree::children(rows),f)==expectation(rows,|x:Tape| f(x.push(false))+f(x.push(true))),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last(); let (b,w)=rows.last();
        let left=causal_coin_tree::children(pre).push((b.push(false),w));
        let both=left.push((b.push(true),w));
        assert(left.drop_last() =~= causal_coin_tree::children(pre));
        assert(both.drop_last() =~= left);
        branch_sum(pre,f);
        assert(expectation(left,f)==expectation(causal_coin_tree::children(pre),f)+w*f(b.push(false)));
        assert(expectation(both,f)==expectation(causal_coin_tree::children(pre),f)+w*f(b.push(false))+w*f(b.push(true)));
        assert(w*(f(b.push(false))+f(b.push(true)))==w*f(b.push(false))+w*f(b.push(true))) by(nonlinear_arith);
    }
}
pub proof fn block_sum(n:nat,w:nat,f:spec_fn(Tape)->nat)
    ensures expectation(fair(n+w),f)==expectation(fair(n),|p:Tape| expectation(fair(w),|b:Tape| f(p+b))),
    decreases w,
{
    if w==0 {
        let single=|p:Tape| expectation(fair(w),|b:Tape| f(p+b));
        assert forall|p:Tape| #[trigger] single(p)==f(p) by {
            assert(p+Seq::empty() =~= p); reveal_with_fuel(expectation,2);
        }
        finite_oracle::agree(fair(n),|p:Tape|expectation(fair(w),|b:Tape| f(p+b)),f);
    } else {
        let m=(w-1) as nat;
        let branch=|p:Tape| f(p.push(false))+f(p.push(true));
        branch_sum(fair(n+m),f); block_sum(n,m,branch);
        let a=|p:Tape| expectation(fair(m),|b:Tape| branch(p+b));
        let b=|p:Tape| expectation(fair(w),|b:Tape| f(p+b));
        assert forall|p:Tape| #[trigger] a(p)==b(p) by {
            let g=|b:Tape| f(p+b);
            branch_sum(fair(m),g);
            assert forall|x:Tape| #[trigger] branch(p+x)==g(x.push(false))+g(x.push(true)) by {
                assert(p+x.push(false) =~= (p+x).push(false));
                assert(p+x.push(true) =~= (p+x).push(true));
            }
            finite_oracle::agree(fair(m),|x:Tape|branch(p+x),|x:Tape|g(x.push(false))+g(x.push(true)));
        }
        finite_oracle::agree(fair(n),a,b);
    }
}
proof fn add_scaled<X>(rows:Law<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat,c:nat)
    ensures expectation(rows,|x:X| c*a(x)+b(x))==c*expectation(rows,a)+expectation(rows,b),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let (x,w)=rows.last();add_scaled(p,a,b,c);
        assert(w*(c*a(x)+b(x))+c*expectation(p,a)+expectation(p,b)
            ==c*(w*a(x)+expectation(p,a))+(w*b(x)+expectation(p,b))) by(nonlinear_arith);
    } else {assert(c*0nat==0) by(nonlinear_arith);}
}
proof fn pointwise_le<X>(rows:Law<X>,a:spec_fn(X)->nat,b:spec_fn(X)->nat)
    requires forall|i:int| 0<=i<rows.len() && rows[i].1>0 ==> #[trigger] a(rows[i].0)<=b(rows[i].0),
    ensures expectation(rows,a)<=expectation(rows,b),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let (x,w)=rows.last();
        assert forall|i:int| 0<=i<p.len() && p[i].1>0 implies #[trigger] a(p[i].0)<=b(p[i].0) by {assert(p[i]==rows[i]);}
        pointwise_le(p,a,b);
        assert(rows[rows.len()-1]==(x,w));
        assert(w*a(x)<=w*b(x)) by(nonlinear_arith) requires w==0||a(x)<=b(x);
    }
}
pub type Budget<Z> = spec_fn(Z,nat,Tape,Difference)->nat;
impl<Z,S,R,C,T,P,U,A> Arm<Z,S,R,C,T,P,U,A> {
    pub open spec fn guarded(self,budget:Budget<Z>,z:Z,k:nat,p:Tape,d:Difference)->nat {
        if self.live(z,k,p) {budget(z,k,p,d)} else {0}
    }
    pub open spec fn cap(self,budget:Budget<Z>,z:Z,k:nat,d:Difference)->nat decreases k {
        if k==0 {0} else {
            let prev=(k-1) as nat;
            weight(fair(self.width))*self.cap(budget,z,prev,d)+
                expectation(fair(prev*self.width),|p:Tape|self.guarded(budget,z,prev,p,d))
        }
    }
    pub open spec fn covers(self,budget:Budget<Z>,z:Z,k:nat,d:Difference)->bool{
        forall|j:nat,p:Tape| j<k && p.len()==j*self.width && self.live(z,j,p)
            ==> #[trigger] self.first_hits(z,j,p,d)<=budget(z,j,p,d)
    }
    pub proof fn class_bound(self,budget:Budget<Z>,z:Z,k:nat,d:Difference)
        requires self.covers(budget,z,k,d),
        ensures expectation(fair(k*self.width),|b:Tape|self.seen(z,k,b,d))<=self.cap(budget,z,k,d),
        decreases k,
    {
        if k==0 {
            assert(k*self.width==0) by(nonlinear_arith) requires k==0;
            let p=self.pair(z,0,Seq::empty()); assert(p.tape.len()==0);
            assert(self.seen(z,0,Seq::empty(),d)==0);
            reveal_with_fuel(expectation,2);
        } else {
            let j=(k-1) as nat; let w=self.width;
            let past=fair(j*w);let fresh=fair(w);let mass=weight(fresh);
            let before=|p:Tape|self.seen(z,j,p,d);
            let final_event=|b:Tape|self.seen(z,k,b,d);
            let after=|p:Tape| expectation(fresh,|b:Tape|final_event(p+b));
            let charge=|p:Tape|self.guarded(budget,z,j,p,d);
            let allowance=|p:Tape| mass*before(p)+charge(p);
            assert(k*w==j*w+w) by(nonlinear_arith) requires k==j+1;
            block_sum(j*w,w,final_event);
            fair_support(j*w); fair_support(w);
            assert forall|i:int| 0<=i<past.len() && past[i].1>0 implies #[trigger] after(past[i].0)<=allowance(past[i].0) by {
                let p=past[i].0;
                assert(p.len()==j*w);
                let extension=|b:Tape| final_event(p+b);
                assert(after(p)==expectation(fresh,extension));
                if self.live(z,j,p) {
                    assert(extension =~= (|b:Tape|self.seen(z,j+1,p+b,d)));
                    assert(after(p)==self.first_hits(z,j,p,d));
                    assert(charge(p)==budget(z,j,p,d));
                    assert(self.first_hits(z,j,p,d)<=budget(z,j,p,d));
                } else {
                    let old=self.cursor(z,j,p);
                    let f=|b:Tape|final_event(p+b);
                    let bound=|_:Tape|before(p);
                    assert forall|m:int| 0<=m<fresh.len() && fresh[m].1>0 implies #[trigger] f(fresh[m].0)<=bound(fresh[m].0) by {
                        let b=fresh[m].0;
                        self.new_block(z,j,p,b);
                        match old {Cursor::Matched(_,_,_)=>{},Cursor::Halted=>{},Cursor::Different(_)=>{}}
                    }
                    pointwise_le(fresh,f,bound); finite_oracle::constant(fresh,bound,before(p));
                    assert(after(p)<=mass*before(p));
                }
            }
            pointwise_le(past,after,allowance);
            assert(expectation(fair(k*w),final_event)==expectation(past,after));
            add_scaled(past,before,charge,mass);
            assert(expectation(past,allowance)==mass*expectation(past,before)+expectation(past,charge));
            assert(self.cap(budget,z,k,d)==mass*self.cap(budget,z,j,d)+expectation(past,charge));
            assert(self.covers(budget,z,j,d));
            self.class_bound(budget,z,j,d);
            assert(mass*expectation(past,before)<=mass*self.cap(budget,z,j,d)) by(nonlinear_arith)
                requires expectation(past,before)<=self.cap(budget,z,j,d);
        }
    }
    pub open spec fn supported(self,budget:Budget<Z>,setup:Law<Z>,k:nat)->bool {
        forall|i:int| 0<=i<setup.len() && setup[i].1>0 ==> #[trigger] self.covers(budget,setup[i].0,k,Difference::Public)
            && self.covers(budget,setup[i].0,k,Difference::Private)
    }
    pub open spec fn total(self,budget:Budget<Z>,setup:Law<Z>,k:nat)->nat {
        expectation(setup,|z:Z| self.cap(budget,z,k,Difference::Public)+self.cap(budget,z,k,Difference::Private))
    }
    pub proof fn local_loss(self,budget:Budget<Z>,setup:Law<Z>,k:nat)
        requires self.supported(budget,setup,k),
        ensures ({
            let h=Horizon{rounds:k,bits_per_round:self.width};
            shared_bit::loss(self.left,self.right,pairs(self.source,self.game,self.observer,self.mask,h,setup))<=self.total(budget,setup,k)
        }),
    {
        let h=Horizon{rounds:k,bits_per_round:self.width};
        let ps=pairs(self.source,self.game,self.observer,self.mask,h,setup);
        let raw=tickets(setup,h.bits());
        let make=|v:(Z,Tape)| self.pair(v.0,k,v.1);
        assert(make =~= (|v:(Z,Tape)| coupled(self.source,self.game,self.observer,self.mask,h,v.0,v.1)));
        assert(ps==pushforward(raw,make));
        let caps=|d:Difference,z:Z|self.cap(budget,z,k,d);
        let incidence=|d:Difference|expectation(ps,|p:Pair<S,R,C,T,P,U,A>| if cause(self.left,self.right,p)==Some(d) {1nat} else {0});
        assert forall|d:Difference| #[trigger] incidence(d)
            <=expectation(setup,|z:Z|caps(d,z)) by {
            let hit=|p:Pair<S,R,C,T,P,U,A>|if cause(self.left,self.right,p)==Some(d){1nat}else{0};
            let seen=|v:(Z,Tape)|self.seen(v.0,k,v.1,d);
            weighted_push(raw,make,hit);
            assert forall|v:(Z,Tape)| #[trigger] seen(v)==hit(make(v)) by {
                let p=make(v);
                original_first(self.left,self.right,p.env,p.host,p.left,p.right,Seq::empty(),p.tape);
            }
            finite_oracle::agree(raw,seen,|v:(Z,Tape)| hit(make(v)));
            ticket_sum(setup,h.bits(),seen);
            let per_seed=|z:Z|expectation(fair(h.bits()),|b:Tape| seen((z,b)));
            assert forall|i:int| 0<=i<setup.len() && setup[i].1>0 implies #[trigger] per_seed(setup[i].0)<=caps(d,setup[i].0) by {
                let z=setup[i].0;
                assert(self.covers(budget,z,k,Difference::Public));
                assert(self.covers(budget,z,k,Difference::Private));
                match d{Difference::Public=>{},Difference::Private=>{}}
                self.class_bound(budget,z,k,d);
                assert((|b:Tape| seen((z,b))) =~= (|b:Tape| self.seen(z,k,b,d)));
                assert(per_seed(z)==expectation(fair(k*self.width),|b:Tape|self.seen(z,k,b,d)));
            }
            pointwise_le(setup,per_seed,|z:Z|caps(d,z));
            assert(incidence(d)==expectation(ps,hit));
            assert(expectation(ps,hit)==expectation(raw,|v:(Z,Tape)| hit(make(v))));
            assert(expectation(ps,hit)==expectation(raw,seen));
            assert(expectation(raw,seen)==expectation(setup,per_seed));
        }
        assert(incidence(Difference::Public)<=expectation(setup,|z:Z|caps(Difference::Public,z)));
        assert(incidence(Difference::Private)<=expectation(setup,|z:Z|caps(Difference::Private,z)));
        add_scaled(setup,|z:Z|caps(Difference::Public,z),|z:Z|caps(Difference::Private,z),1);
        assert((|z:Z|1nat*caps(Difference::Public,z)+caps(Difference::Private,z))
             =~= (|z:Z|self.cap(budget,z,k,Difference::Public)+self.cap(budget,z,k,Difference::Private)));
        let a=|z:Z|caps(Difference::Public,z); let b=|z:Z|caps(Difference::Private,z);
        let sum=|z:Z| self.cap(budget,z,k,Difference::Public)+self.cap(budget,z,k,Difference::Private);
        assert((|z:Z| 1nat*a(z)+b(z)) =~= sum);
        assert(self.total(budget,setup,k)==expectation(setup,a)+expectation(setup,b));
        assert(shared_bit::loss(self.left,self.right,ps)==incidence(Difference::Public)+incidence(Difference::Private));
    }
}

pub proof fn application_budget<Z,S,R,C,T,M,U,A,D,B,Q,G,K,O,P>(
    deployed:World<S,C,P,U,A>,ideal:World<R,T,P,U,A>,prepare:shared_bit::Prepare<M,U,A,D,B,Q>,
    finish:shared_bit::Finish<B,O,M,P>,real_oracle:shared_bit::Oracle<G,Q,K,O>,
    dummy_oracle:shared_bit::Oracle<G,Q,K,O>,obs:Observer<Z,P,U,A>,
    source:Sampling<Z,S,C>,functionality:Sampling<Z,R,T>,game:Sampling<Z,(M,G),(D,K)>,
    lm:Policy<Z>,rm:Policy<Z>,setup:Law<Z>,h:Horizon,eps:nat,lb:Budget<Z>,rb:Budget<Z>)
    requires weight(setup)>0,
        ({
            let l=shared_bit::driver(prepare,finish,real_oracle);
            let r=shared_bit::driver(prepare,finish,dummy_oracle);
            let common=trial_sampling::trials(game,obs,h,setup);
            let x=shared_bit::accepts(l,common); let y=shared_bit::accepts(r,common);
            let mass=weight(common);
            &&& confined_boundary::receipt_channel_hybrid::guess(x,y,mass)<=confined_boundary::receipt_channel_hybrid::guess(y,x,mass)+2*eps
            &&& confined_boundary::receipt_channel_hybrid::guess(y,x,mass)<=confined_boundary::receipt_channel_hybrid::guess(x,y,mass)+2*eps
            &&& (Arm{left:deployed,right:l,source,game,observer:obs,mask:lm,width:h.bits_per_round}).supported(lb,setup,h.rounds)
            &&& (Arm{left:ideal,right:r,source:functionality,game,observer:obs,mask:rm,width:h.bits_per_round}).supported(rb,setup,h.rounds)
        }),
    ensures ({
        let l=shared_bit::driver(prepare,finish,real_oracle); let r=shared_bit::driver(prepare,finish,dummy_oracle);
        let actual=trial_sampling::trials(source,obs,h,setup);let sim=trial_sampling::trials(functionality,obs,h,setup);
        let a=shared_bit::accepts(deployed,actual);let b=shared_bit::accepts(ideal,sim);
        let lc=(Arm{left:deployed,right:l,source,game,observer:obs,mask:lm,width:h.bits_per_round}).total(lb,setup,h.rounds);
        let rc=(Arm{left:ideal,right:r,source:functionality,game,observer:obs,mask:rm,width:h.bits_per_round}).total(rb,setup,h.rounds);
        &&& a<=b+lc+eps+rc && b<=a+lc+eps+rc
        &&& weight(actual)==weight(sim) && weight(actual)==weight(setup)*power(2,h.bits()) && weight(actual)>0
    })
{
    trial_sampling::sampled_application_bound(deployed,ideal,prepare,finish,real_oracle,dummy_oracle,obs,
        source,functionality,game,lm,rm,setup,h,eps);
    let l=shared_bit::driver(prepare,finish,real_oracle); let r=shared_bit::driver(prepare,finish,dummy_oracle);
    (Arm{left:deployed,right:l,source,game,observer:obs,mask:lm,width:h.bits_per_round}).local_loss(lb,setup,h.rounds);
    (Arm{left:ideal,right:r,source:functionality,game,observer:obs,mask:rm,width:h.bits_per_round}).local_loss(rb,setup,h.rounds);
    fair_support(h.bits());
}

}
}
