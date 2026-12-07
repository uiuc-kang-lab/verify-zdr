//! Deferred worker selection for the dynamic application vote.
use vstd::prelude::*;
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use roster::{noise,workers as w};
use crate::{decoding,delayed::Parked,dispatch_population,dynamic_emission as d,frame_backend as fb,
    handles,hybrid as h,ideal_sender,stops as f,tester};

verus! {
pub struct Cache {pub rows:w::Rows,pub failed:bool}

pub open spec fn empty()->Cache {Cache{rows:seq![],failed:false}}

// A failure is counted once and cached even though it contributes no output row.
pub open spec fn examined(c:Cache)->nat {c.rows.len()+if c.failed{1nat}else{0nat}}
pub open spec fn good(ws:w::Workers,t:f::Tape,c:Cache)->bool {
    let all=handles::prefix(ws,t,0);
    c.rows.len()<=all.len() && c.rows==all.take(c.rows.len() as int)
        && (c.failed ==> c.rows.len()==all.len() && c.rows.len()<ws.len())
}
pub open spec fn advance(ws:w::Workers,t:f::Tape,c:Cache,target:nat)->Cache
    decreases target-c.rows.len(),
{
    if c.failed || c.rows.len() >= target {c} else {
        let j=c.rows.len() as int;
        if j>=ws.len() || j>=t.len() || !f::pass(ws[j].law,t[j].0,t[j].1){
            Cache{failed:true,..c}
        }else{
            let row=decoding::pick(ws[j].law,t[j].0,t[j].1);
            advance(ws,t,Cache{rows:c.rows.push(row),failed:false},target)
        }
    }
}
pub proof fn advance_correct(ws:w::Workers,t:f::Tape,c:Cache,target:nat)
    requires good(ws,t,c),target<=ws.len(),
    ensures ({
        let next=advance(ws,t,c,target);let n=c.rows.len();let all=handles::prefix(ws,t,0);
        &&& good(ws,t,next)
        &&& next.rows.len()==if n>=target{n}else if all.len()<target{all.len()}else{target}
        &&& next.failed==(c.failed || target>all.len())
        &&& examined(next)>=examined(c)
    }),
    decreases target-c.rows.len(),
{
    handles::picked(ws,t,0);
    let j=c.rows.len() as int;let all=handles::prefix(ws,t,0);
    if !c.failed && j<target{
        if j<t.len() && f::pass(ws[j].law,t[j].0,t[j].1){
            assert(j<all.len());
            let row=decoding::pick(ws[j].law,t[j].0,t[j].1);
            assert(c.rows.push(row) =~= all.take(j+1));
            advance_correct(ws,t,Cache{rows:c.rows.push(row),failed:false},target);
        }else{
            if j<all.len(){ assert(all[j]==decoding::pick(ws[j].law,t[j].0,t[j].1)); }
            assert(j==all.len());
        }
    }
}
pub open spec fn need(m:d::Move)->Option<nat>{
    match m {d::Move::Honest(j) => Some(j),d::Move::Send(call,true)=>Some(call.socket),_=>None}
}
pub open spec fn fill(s:h::Roster,t:f::Tape,c:Cache,m:d::Move)->Cache{
    match need(m){Some(j) if j<s.len()=>advance(h::laws(s),t,c,j+1),_=>c}
}
pub open spec fn epochs<N:noise::Primitives>(s:h::Roster,c:Cache)->Seq<Parked>{
    Seq::new(s.len(),|j:int| if j<c.rows.len(){tester::channel::<N>(s[j],c.rows[j],false).state}else{handles::inert()})
}
pub proof fn step_equal<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,c:Cache,
    p:d::Platform<P>,u:d::State,b:Seq<u8>,signal:Seq<u8>,act:crate::emission::Action,m:d::Move)
    requires good(h::laws(s),t,c),
    ensures ({
        let n=fill(s,t,c,m);
        &&& good(h::laws(s),t,n)
        &&& d::apply::<D,P>(epochs::<N>(s,n),p,u,b,signal,act,m)==d::apply::<D,P>(handles::bank::<N>(s,t),p,u,b,signal,act,m)
        &&& need(m).is_none() ==> n==c
    })
{
    handles::width(s);
    let next=fill(s,t,c,m);
    let a=epochs::<N>(s,next);let z=handles::bank::<N>(s,t);
    if let Some(j)=need(m){
        if j<s.len(){
            advance_correct(h::laws(s),t,c,j+1);
            let all=handles::prefix(h::laws(s),t,0);
            if j<all.len(){assert(next.rows[j as int]==all[j as int]);}
            assert(a[j as int]==z[j as int]);
        }
    }
    match m{
        d::Move::Send(call,true)=>{assert(ideal_sender::emit(a,call)==ideal_sender::emit(z,call));},
        _=>{},
    }
}
pub open spec fn run<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,c:Cache,p:d::Platform<P>,
    u:d::State,policy:d::Policy,fuel:nat)->(d::State,Cache) decreases fuel{
    if fuel==0{(u,c)}else{match d::turn(p,policy,u){
        None=>(u,c),Some((b,signal,act))=>{
            let m=d::chosen(policy,p,u,signal,act);
            let n=fill(s,t,c,m);
            let next=d::apply::<D,P>(epochs::<N>(s,n),p,u,b,signal,act,m);
            run::<N,D,P>(s,t,n,p,next,policy,(fuel-1) as nat)
        }
    }}
}
pub proof fn every_cut<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,c:Cache,p:d::Platform<P>,
    u:d::State,policy:d::Policy,fuel:nat)
    requires good(h::laws(s),t,c),
    ensures run::<N,D,P>(s,t,c,p,u,policy,fuel).0==d::play::<D,P>(handles::bank::<N>(s,t),p,u,policy,fuel),
    decreases fuel,
{
    if fuel>0{
        if let Some((b,signal,act))=d::turn(p,policy,u){
            let m=d::chosen(policy,p,u,signal,act);let n=fill(s,t,c,m);
            step_equal::<N,D,P>(s,t,c,p,u,b,signal,act,m);
            every_cut::<N,D,P>(s,t,n,p,d::apply::<D,P>(epochs::<N>(s,n),p,u,b,signal,act,m),policy,(fuel-1) as nat);
        }
    }
}
pub open spec fn vote<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,policy:d::Policy,fuel:nat)->bool{
    let result=run::<N,D,P>(s,t,empty(),p,d::start(p,permits),policy,fuel);
    d::ballot(p, result.0.app)
}
pub proof fn vote_equal<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    permits:Seq<fb::Permit>,policy:d::Policy,fuel:nat)
    ensures vote::<N,D,P>(s,t,p,permits,policy,fuel)==dispatch_population::raw::<N,D,P>(s,p,permits,fuel,policy)(t),
{
    let rows=handles::prefix(h::laws(s),t,0);
    assert(rows.take(0) =~= seq![]);
    every_cut::<N,D,P>(s,t,empty(),p,d::start(p,permits),policy,fuel);
}

pub proof fn same_tally<N:noise::Primitives,D:Hash,P:Primitives,S,K,T,L,R,Y>(
    v:crate::complete::Case<S,K,T,L,R,Y>,p:d::Platform<P>,policy:d::Policy)
    ensures ({
        let lazy=|_:bool,t:f::Tape|w::value(vote::<N,D,P>(v.roster,t,p,v.tape,policy,v.fuel));
        f::tally(h::laws(v.roster),v.plan,lazy)==dispatch_population::all::<N,D,P,S,K,T,L,R,Y>(v,p,policy)
    }),
{
    let s=v.roster;
    let lazy=|_:bool,t:f::Tape|w::value(vote::<N,D,P>(s,t,p,v.tape,policy,v.fuel));
    let raw=dispatch_population::raw::<N,D,P>(s,p,v.tape,v.fuel,policy);
    let baseline=|_:bool,t:f::Tape|w::value(raw(t));
    assert forall|classification:bool,t:f::Tape| #[trigger] lazy(classification,t)==baseline(classification,t) by{
        vote_equal::<N,D,P>(s,t,p,v.tape,policy,v.fuel);
    }
    assert(lazy =~= baseline);
}

// The high-water mark is defined using only decisions of the original application.
pub open spec fn requested(s:h::Roster,m:d::Move,n:nat)->nat{
    match need(m){Some(j) if j<s.len() && j>=n=>j+1,_=>n}
}
pub open spec fn high<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,p:d::Platform<P>,
    u:d::State,policy:d::Policy,fuel:nat,n:nat)->nat decreases fuel{
    if fuel==0{n}else{match d::turn(p,policy,u){
        None=>n,Some((b,sg,act))=>{
            let m=d::chosen(policy,p,u,sg,act);
            high::<N,D,P>(s,t,p,d::apply::<D,P>(handles::bank::<N>(s,t),p,u,b,sg,act,m),policy,
                (fuel-1) as nat,requested(s,m,n))
        }
    }}
}
pub open spec fn limit(ws:w::Workers,t:f::Tape,n:nat)->Cache{
    let v=handles::prefix(ws,t,0);
    Cache{rows:v.take((if n<v.len(){n}else{v.len()}) as int),failed:v.len()<n}
}
pub proof fn work<N:noise::Primitives,D:Hash,P:Primitives>(s:h::Roster,t:f::Tape,c:Cache,p:d::Platform<P>,
    u:d::State,policy:d::Policy,fuel:nat,n:nat)
    requires n<=s.len(),good(h::laws(s),t,c),c==limit(h::laws(s),t,n),
    ensures run::<N,D,P>(s,t,c,p,u,policy,fuel).1==
        limit(h::laws(s),t,high::<N,D,P>(s,t,p,u,policy,fuel,n)),
    decreases fuel,
{
    handles::width(s);
    if fuel>0{
        if let Some((b,sg,act))=d::turn(p,policy,u){
            let m=d::chosen(policy,p,u,sg,act);let next=fill(s,t,c,m);let k=requested(s,m,n);
            step_equal::<N,D,P>(s,t,c,p,u,b,sg,act,m);
            if let Some(j)=need(m){if j<s.len(){advance_correct(h::laws(s),t,c,j+1);}}
            assert(next==limit(h::laws(s),t,k));
            work::<N,D,P>(s,t,next,p,d::apply::<D,P>(epochs::<N>(s,next),p,u,b,sg,act,m),policy,(fuel-1) as nat,k);
        }
    }
}

// The native cursor borrows the original arbitrary-width first accepted coordinates.
pub struct Cursor<'a> {entries:Vec<crate::factor::Pick<'a>>,failed:bool}
impl<'a> Cursor<'a>{
    pub closed spec fn state(&self,ws:w::Workers)->Cache{
        Cache{failed:self.failed,rows:Seq::new(self.entries.len() as nat,|j:int|{
            let k=self.entries@[j];
            k.context as nat*roster::product::rows::width(ws[j].law)+crate::wide::value(k.coordinate@)
        })}
    }
    pub fn new()->(out:Self)
        ensures forall|ws:w::Workers| #[trigger] out.state(ws)==empty(),
    {let out=Self{entries:Vec::new(),failed:false};
        proof{assert forall|ws:w::Workers| #[trigger] out.state(ws)==empty() by{
            assert(out.state(ws).rows =~= seq![]);
        }}
        out
    }
    pub fn seek(&mut self,inputs:&'a [crate::exhaustion::Input],target:usize,Ghost(ws):Ghost<w::Workers>,Ghost(t):Ghost<f::Tape>)->(calls:usize)
        requires crate::exhaustion::valid(ws,t,inputs@),target<=ws.len(),good(ws,t,old(self).state(ws)),
        ensures final(self).state(ws)==advance(ws,t,old(self).state(ws),target as nat),
            old(self).state(ws).rows.len()+calls as nat+(if old(self).state(ws).failed{1nat}else{0nat})==examined(final(self).state(ws)),
    {
        let ghost begin=self.state(ws);
        let mut calls=0usize;
        while !self.failed && self.entries.len()<target
            invariant crate::exhaustion::valid(ws,t,inputs@),target<=ws.len(),good(ws,t,self.state(ws)),
                advance(ws,t,begin,target as nat)==advance(ws,t,self.state(ws),target as nat),
                examined(begin)+calls==examined(self.state(ws)),
            decreases if self.failed {0int} else {target-self.entries.len()},
        {
            let j=self.entries.len();let ghost old=self.state(ws);
            let p=Ghost(ws[j as int].law);
            let input=&inputs[j];
            proof{assert(inputs@[j as int]==*input);}
            let k=decoding::physical(input,p);
            calls+=1;
            match k {
                None=>{self.failed=true;proof{assert(self.state(ws).rows =~= old.rows);}},
                Some(chosen)=>{self.entries.push(chosen);
                    proof{assert(self.state(ws).rows =~= old.rows.push(decoding::pick(ws[j as int].law,t[j as int].0,t[j as int].1)));}
                },
            }
            proof{
                advance_correct(ws,t,old,j as nat+1);
                assert(self.state(ws)==advance(ws,t,old,j as nat+1)) by{reveal_with_fuel(advance,2);}
                reveal_with_fuel(advance,2);
            }
        }
        calls
    }
    // Project the requested row handle only. Internal prefix selections never
    // become host replies. The caller supplies the address of its reached move.
    pub fn lookup(&mut self,inputs:&'a [crate::exhaustion::Input],address:Option<usize>,
        Ghost(s):Ghost<h::Roster>,Ghost(t):Ghost<f::Tape>,Ghost(m):Ghost<d::Move>)
        ->(out:(Option<(usize,&'a [u8])>,usize))
        requires crate::exhaustion::valid(h::laws(s),t,inputs@),good(h::laws(s),t,old(self).state(h::laws(s))),
            need(m)==(match address{Some(j)=>Some(j as nat),None=>None}),
        ensures ({
            let ws=h::laws(s);let before=old(self).state(ws);let after=final(self).state(ws);
            &&& after==fill(s,t,before,m)
            &&& examined(before)+out.1==examined(after)
            &&& out.0.is_some()==(address matches Some(j) && j<after.rows.len())
            &&& out.0 matches Some((k,word)) ==> ({
                let j=address.unwrap() as int;
                k as nat*roster::product::rows::width(ws[j].law)+crate::wide::value(word@)==after.rows[j]
            })
        }),
    {
        let Some(j)=address else{return (None,0);};
        proof{handles::width(s);handles::picked(h::laws(s),t,0);}
        if j>=inputs.len(){return (None,0);}
        let calls=self.seek(inputs,j+1,Ghost(h::laws(s)),Ghost(t));
        if j<self.entries.len(){let k=&self.entries[j];(Some((k.context,k.coordinate)),calls)}
        else{(None,calls)}
    }

}
}
