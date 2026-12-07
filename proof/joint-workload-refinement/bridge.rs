use crate::{app as a,dispatch::{Action,Public,Board,Event,world},history as issued,joint as j,marginal::*};
use j::finite_oracle::{Law,weight,expectation};
use confined_boundary::{effects::Hash,nitro_client::Initiator,noise_nk::Primitives};
use confined_producer::{Producer,issued_model};
use vstd::prelude::*;
verus! {
#[verifier::reject_recursive_types(V)]
pub struct Common<V>{
    pub env:spec_fn(Seq<V>,j::History<Public>)->Option<((),j::Bytes)>,
    pub host:spec_fn(Seq<V>,j::HostHistory<Public>,j::Bytes)->Action,
    pub test:spec_fn(Seq<V>,j::History<Public>)->bool,
}
pub open spec fn project<P>(h:j::History<P>,show:spec_fn(P)->Public)->j::History<Public>{
    h.map(|_:int,r:j::Round<P>|j::Round{signal:r.signal,public:show(r.public),private:r.private})
}
pub open spec fn host_project<P>(h:j::HostHistory<P>,show:spec_fn(P)->Public)->j::HostHistory<Public>{
    h.map(|_:int,r:(j::Bytes,P)|(r.0,show(r.1)))
}
pub proof fn public_only<P>(h:j::History<P>,show:spec_fn(P)->Public)
    ensures j::host_history(project(h,show))==host_project(j::host_history(h),show) {
    assert(j::host_history(project(h,show))=~=host_project(j::host_history(h),show));
}
impl<V> Common<V>{
    pub open spec fn viewer<P>(self,show:spec_fn(P)->Public)->a::Viewer<V,P,(),Action>{
        a::Viewer{env:|v:Seq<V>,h:j::History<P>|(self.env)(v,project(h,show)),
                  host:|v:Seq<V>,h:j::HostHistory<P>,s:j::Bytes|(self.host)(v,host_project(h,show),s),
                  test:|v:Seq<V>,h:j::History<P>|(self.test)(v,project(h,show))}
    }
}
pub struct Bank<V,P:Primitives,N:Initiator,H:confined_boundary::composition::Handler>{
    pub prefix:Seq<V>,pub board:Board,pub tape:Seq<Event<P,N,H>>,
}
impl<V,P:Primitives,N:Initiator,H:confined_boundary::composition::Handler> Bank<V,P,N,H>{
    pub open spec fn trial(self,o:Common<V>)->j::Trial<Board,Event<P,N,H>,Public,(),Action>{
        let z=self.prefix;
        j::Trial{env:|h|(o.env)(z,h),host:|h,s|(o.host)(z,h,s),test:|h|(o.test)(z,h),state:self.board,tape:self.tape}
    }
    pub open spec fn history(self,o:Common<V>)->j::History<Public>{
        let t=self.trial(o);j::run(world(),t.env,t.host,t.state,Seq::empty(),t.tape)
    }
    pub open spec fn vote(self,o:Common<V>)->nat{j::bit(world(),self.trial(o))}
}
pub struct Cell<B>{pub source:int,pub target:int,pub matched:int,pub packet:int,pub left:B}
pub open spec fn source<B>(z:Cell<B>)->int{z.source}
pub open spec fn target<B>(z:Cell<B>)->int{z.target}
pub open spec fn matched<B>(z:Cell<B>)->int{z.matched}
pub open spec fn packet<B>(z:Cell<B>)->int{z.packet}
pub type Noisy<P,N,H>=(Board,Seq<Event<P,N,H>>);
pub open spec fn pair<V,P:Primitives,N:Initiator,H:confined_boundary::composition::Handler>(
    b:Bank<V,P,N,H>,l:Noisy<P,N,H>,o:Common<V>)->issued::Row<P,N,H>{
    let t=b.trial(o);
    j::Pair{env:t.env,host:t.host,test:t.test,left:l.0,right:t.state,tape:Seq::new(t.tape.len(),|i:int|(l.1[i],t.tape[i]))}
}
pub proof fn columns<V,P:Primitives,N:Initiator,H:confined_boundary::composition::Handler>(
    b:Bank<V,P,N,H>,l:Noisy<P,N,H>,o:Common<V>)
    requires l.1.len()==b.tape.len(),
    ensures j::rtrial(pair(b,l,o))==b.trial(o),j::ltrial(pair(b,l,o))==(Bank{prefix:b.prefix,board:l.0,tape:l.1}).trial(o),
{
    let p=pair(b,l,o);
    assert(j::ltrial(p).tape=~=l.1);assert(j::rtrial(p).tape=~=b.tape);
}
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
pub struct Projection<S,V,I,R,C,T>{
    pub prefix:a::Prefix<S,V,I>,pub own:a::Own<S,I,V>,pub machine:j::World<R,C,T,(),Action>,
    pub sample:a::Sampling<a::End<S,V>,R,C>,pub observer:Common<V>,pub show:spec_fn(T)->Public,pub horizon:a::Horizon,
}
impl<S,V,I,R,C,T> Projection<S,V,I,R,C,T>{
    pub open spec fn tickets(self)->Law<(a::End<S,V>,a::Tape)>{
        a::tickets(self.prefix.actual(self.own),self.horizon.bits())
    }
    pub open spec fn opened(self)->Law<(a::End<S,V>,a::Tape)>{
        a::tickets(self.prefix.setup(),self.horizon.bits())
    }
    pub open spec fn word(self,t:(a::End<S,V>,a::Tape))->(Seq<V>,j::History<Public>){
        let r=a::record(self.prefix,self.machine,self.sample,self.observer.viewer(self.show),self.horizon,t);
        (r.0,project(r.1,self.show))
    }
    pub open spec fn vote(self,t:(a::End<S,V>,a::Tape))->nat{
        let r=self.word(t);if (self.observer.test)(r.0,r.1){1nat}else{0nat}
    }
    pub open spec fn votes(self)->nat{
        let v=self.observer.viewer(self.show);
        a::accept(v,a::experiment(self.prefix,self.own,self.machine,self.sample,v,self.horizon))
    }
    pub proof fn actual(self) ensures self.votes()==expectation(self.tickets(),|x|self.vote(x)) {
        let v=self.observer.viewer(self.show);
        let record=|x|a::record(self.prefix,self.machine,self.sample,v,self.horizon,x);
        let test=|r:a::Transcript<V,T>|if (v.test)(r.0,r.1){1nat}else{0nat};
        j::sum_map(self.tickets(),record,test);
        j::finite_oracle::agree(self.tickets(),|x|test(record(x)),|x|self.vote(x));
    }
}
pub type Cells<P,N,H>=Law<Cell<Noisy<P,N,H>>>;
pub type Packets=Law<Seq<crate::guard::Row>>;
pub open spec fn active<B>(c:Cell<B>,pack:Packets)->bool{
    c.matched>=0 && !crate::guard::cut(pack[c.packet].0)
}
pub open spec fn covered<S,V,I,R,C,T,P:Primitives,N:Initiator,H:confined_boundary::composition::Handler>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,H>>,pack:Packets,c:Cell<Noisy<P,N,H>>)->bool {
    let o=a.observer;let x=a.tickets()[c.source].0;let word=a.word(x);let y=ys[c.target].0;
    &&& 0<=c.source<a.tickets().len() && 0<=c.target<ys.len() && 0<=c.packet<pack.len()
    &&& c.matched<0 || (c.matched<a.opened().len() && x==a.opened()[c.matched].0)
    &&& y.prefix==word.0 && y.tape.len()<=a.horizon.rounds
    &&& if active(c,pack) {
        let l=Bank{prefix:y.prefix,board:c.left.0,tape:c.left.1};
        &&& l.tape.len()==y.tape.len() && l.history(o)==word.1
    } else {y.history(o)==word.1}
}
pub open spec fn loss<'a,V,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    o:Common<V>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,c:Cell<Noisy<P,N,Producer<'a,F>>>)->nat {
    let y=ys[c.target].0;let l=Bank{prefix:y.prefix,board:c.left.0,tape:c.left.1};
    if active(c,pack) && l.history(o)!=y.history(o){issued::bad(pair(y,c.left,o),issued::model::<P,N,D,F>())}else{0}
}
pub proof fn local<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,c:Cell<Noisy<P,N,Producer<'a,F>>>)
    requires covered(a,ys,pack,c),
    ensures ({
        let j=a.vote(a.tickets()[c.source].0);let k=ys[c.target].0.vote(a.observer);
        let u=loss::<V,P,N,D,F>(a.observer,ys,pack,c);
        &&& j<=k+u && k<=j+u && u<=1
        &&& !active(c,pack) ==> u==0 && j==k
        &&& u==(if a.word(a.tickets()[c.source].0).1!=ys[c.target].0.history(a.observer){1nat}else{0nat})
        &&& active(c,pack) ==> u<=issued::bad(pair(ys[c.target].0,c.left,a.observer),issued::model::<P,N,D,F>())
    }),
{
    let y=ys[c.target].0;let o=a.observer;
    if active(c,pack){
        let r=pair(y,c.left,o);columns(y,c.left,o);
        let one=seq![(r,1nat)];issued::interleaved_model::<P,N,D,F>(one);
        reveal_with_fuel(j::pushforward,2);assert(one.drop_last().len()==0);assert(one.last()==(r,1nat));
        let cmp=issued::model::<P,N,D,F>();
        if issued::bad(r,cmp)==0 {
            assert forall|x:confined_boundary::issued_worlds::Run<P,N,Producer<'a,F>>,y:confined_boundary::issued_worlds::Run<P,N,Producer<'a,F>>|
                #[trigger] cmp(x,y) implies confined_boundary::issued_worlds::observation(x)==confined_boundary::issued_worlds::observation(y) by {
                    issued_model::same_model_observation::<P,N,D,F>(x,y);
                }
            let l=j::ltrial(r);let h=j::rtrial(r);
            issued::histories(r.left,r.right,r.env,r.host,Seq::empty(),l.tape,h.tape,cmp);
        }
        let ls=j::pushforward(one,|p|j::ltrial(p));let rs=j::pushforward(one,|p|j::rtrial(p));
        assert(ls=~=seq![(j::ltrial(r),1nat)]);assert(rs=~=seq![(j::rtrial(r),1nat)]);
        assert(ls.drop_last().len()==0 && rs.drop_last().len()==0 && one.drop_last().len()==0);
        reveal_with_fuel(expectation,2);
        let v=|t|j::bit(world::<P,N,Producer<'a,F>>(),t);
        assert(expectation(ls,v)==v(j::ltrial(r)));assert(expectation(rs,v)==v(j::rtrial(r)));
        assert(expectation(one,|p|issued::bad(p,issued::model::<P,N,D,F>()))==issued::bad(r,issued::model::<P,N,D,F>()));
    }
}
pub proof fn adjacent<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,
    cells:Cells<P,N,Producer<'a,F>>,scale:nat,other_scale:nat,device:nat,base:nat)
    requires scale>0,other_scale>0,
        balances(cells,|c|source(c),a.tickets(),scale),balances(cells,|c|target(c),ys,other_scale),
        balances(cells,|c|matched(c),a.opened(),scale),balances(cells,|c|packet(c),pack,scale),
        forall|i:int|0<=i<cells.len() && (#[trigger]cells[i]).1>0 ==> covered(a,ys,pack,cells[i].0),
        device<=a.votes()+base,a.votes()<=device+base,
    ensures ({
        let target=expectation(ys,|y:Bank<V,P,N,Producer<'a,F>>|y.vote(a.observer));
        let u=expectation(cells,|c|loss::<V,P,N,D,F>(a.observer,ys,pack,c));
        &&& scale*a.votes()<=other_scale*target+u && other_scale*target<=scale*a.votes()+u
        &&& scale*device<=other_scale*target+scale*base+u && other_scale*target<=scale*device+scale*base+u
    })
{
    let o=a.observer;let xs=a.tickets();
    let f=|x|a.vote(x);let g=|y:Bank<V,P,N,Producer<'a,F>>| y.vote(o);
    let l=|c:Cell<Noisy<P,N,Producer<'a,F>>>|f(xs[c.source].0);
    let r=|c:Cell<Noisy<P,N,Producer<'a,F>>>|g(ys[c.target].0);
    let u=|c|loss::<V,P,N,D,F>(o,ys,pack,c);
    assert forall|i:int|0<=i<cells.len() && (#[trigger]cells[i]).1>0 implies ({
        let c=cells[i].0;l(c)<=r(c)+u(c) && r(c)<=l(c)+u(c)
    }) by {local::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells[i].0);}
    differences(cells,l,r,u);
    projected(cells,|c|source(c),xs,scale,f,l);projected(cells,|c|target(c),ys,other_scale,g,r);a.actual();
    let src=a.votes();let dst=expectation(ys,g);let extra=expectation(cells,u);
    assert(scale*device<=other_scale*dst+scale*base+extra && other_scale*dst<=scale*device+scale*base+extra) by(nonlinear_arith)
        requires scale*src<=other_scale*dst+extra,other_scale*dst<=scale*src+extra,device<=src+base,src<=device+base;
}

pub open spec fn refuses(w:Seq<crate::guard::Row>)->nat{if crate::guard::cut(w){1nat}else{0nat}}
pub open spec fn refusal<B>(c:Cell<B>,pack:Packets)->nat{refuses(pack[c.packet].0)}
pub proof fn strata<B,X,Y>(rows:Law<Cell<B>>,original:Law<X>,live:Law<X>,right:Law<Y>,pack:Packets,s:nat,t:nat)
    requires balances(rows,|c|source(c),original,s),balances(rows,|c|matched(c),live,s),
        balances(rows,|c|target(c),right,t),balances(rows,|c|packet(c),pack,s),
        forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> ({
            let c=rows[i].0;c.source>=0 && c.target>=0 && c.packet>=0
        }),
    ensures weight(rows)==s*weight(original),weight(rows)==t*weight(right),
        expectation(rows,|c:Cell<B>|if c.matched>=0{1nat}else{0nat})==s*weight(live),
        expectation(rows,|c:Cell<B>|refusal(c,pack))
            ==s*expectation(pack,|w|refuses(w)),
{
    let unit=|_:X|1nat;let un=|_:Y|1nat;let cs=|_:Cell<B>|1nat;
    let covered=|c:Cell<B>|if c.matched>=0{1nat}else{0nat};
    let risk=|w|refuses(w);
    projected(rows,|c|source(c),original,s,unit,cs);projected(rows,|c|target(c),right,t,un,cs);
    projected(rows,|c|matched(c),live,s,unit,covered);projected(rows,|c|packet(c),pack,s,risk,|c:Cell<B>|refusal(c,pack));
    j::finite_oracle::constant(rows,cs,1);j::finite_oracle::constant(original,unit,1);
    j::finite_oracle::constant(live,unit,1);j::finite_oracle::constant(right,un,1);
}
pub proof fn projection_keeps<P>(h:j::History<P>,show:spec_fn(P)->Public,i:int)
    requires 0<=i<h.len(),
    ensures project(h,show).len()==h.len(),project(h,show)[i].signal==h[i].signal,
        project(h,show)[i].private==h[i].private,project(h,show)[i].public==show(h[i].public),
{}
pub open spec fn cost<S,V,I,R,C,T>(a:Projection<S,V,I,R,C,T>,epsilon:nat,lc:nat,rc:nat,arms:nat)->nat{
    let p=a.prefix;let q=j::finite_oracle::power(2,a.horizon.bits());let live=weight(p.setup());
    a::transfer(p.total(),live,p.bad(),q,if live==0{0nat}else{epsilon+lc+rc},arms)
}
pub proof fn binary<X>(r:Law<X>,f:spec_fn(X)->nat)
    requires forall|x:X| #[trigger]f(x)<=1,
    ensures expectation(r,f)<=weight(r),decreases r.len(),
{
    if r.len()>0{binary(r.drop_last(),f);let n=r.last().1;let x=r.last().0;
        assert(n*f(x)<=n) by(nonlinear_arith) requires f(x)<=1;
    }
}
pub proof fn mass<S,V,I,R,C,T>(a:Projection<S,V,I,R,C,T>)
    ensures weight(a.tickets())==weight(a::experiment(a.prefix,a.own,a.machine,a.sample,a.observer.viewer(a.show),a.horizon)),
{
    let v=a.observer.viewer(a.show);
    let f=|x|a::record(a.prefix,a.machine,a.sample,v,a.horizon,x);
    let one=|_:a::Transcript<V,T>|1nat;
    j::sum_map(a.tickets(),f,one);
    j::finite_oracle::constant(a.tickets(),|x|one(f(x)),1);
    j::finite_oracle::constant(j::pushforward(a.tickets(),f),one,1);
}
// The first four numeric hypotheses below are the exact two source weights
// and both orientations of the prior ordinary application theorem. They
// refer to its original experiments and transfer, before this adjacent edge.
pub proof fn application<'a,S,V,I,A,B,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    dev:Projection<S,V,I,A,B,T>,a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,
    pack:Packets,cells:Cells<P,N,Producer<'a,F>>,s:nat,t:nat,epsilon:nat,lc:nat,rc:nat,arms:nat)
    requires dev.prefix==a.prefix,dev.observer==a.observer,dev.show==a.show,dev.horizon==a.horizon,
        s>0,t>0,({
            let w=a.prefix.total()*j::finite_oracle::power(2,a.horizon.bits());let c=cost(a,epsilon,lc,rc,arms);
            &&& weight(a::experiment(a.prefix,a.own,a.machine,a.sample,a.observer.viewer(a.show),a.horizon))==w
            &&& weight(a::experiment(dev.prefix,dev.own,dev.machine,dev.sample,dev.observer.viewer(dev.show),dev.horizon))==w
            &&& a.votes()<=dev.votes()+c && dev.votes()<=a.votes()+c
        }),
        balances(cells,|z|source(z),a.tickets(),s),balances(cells,|z|target(z),ys,t),
        balances(cells,|z|matched(z),a.opened(),s),balances(cells,|z|packet(z),pack,s),
        forall|i:int|0<=i<cells.len() && (#[trigger]cells[i]).1>0 ==> covered(a,ys,pack,cells[i].0),
    ensures ({
        let w=a.prefix.total()*j::finite_oracle::power(2,a.horizon.bits());let whole=s*w;
        let refvotes=s*a.votes();let left=s*dev.votes();let right=t*expectation(ys,|y:Bank<V,P,N,Producer<'a,F>>|y.vote(a.observer));
        let u=expectation(cells,|c|loss::<V,P,N,D,F>(a.observer,ys,pack,c));
        let cap=a::least(whole,s*cost(a,epsilon,lc,rc,arms)+u);
        &&& weight(cells)==whole && whole==t*weight(ys)
        &&& refvotes<=right+u && right<=refvotes+u
        &&& left<=right+cap && right<=left+cap && left<=whole && right<=whole
        &&& left+(whole-right) <= whole+cap && right+(whole-left)<=whole+cap
    })
{
    let w=a.prefix.total()*j::finite_oracle::power(2,a.horizon.bits());let c=cost(a,epsilon,lc,rc,arms);
    let f=|y:Bank<V,P,N,Producer<'a,F>>|y.vote(a.observer);
    let target=expectation(ys,f);let device=dev.votes();
    let u=expectation(cells,|z|loss::<V,P,N,D,F>(a.observer,ys,pack,z));
    adjacent::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,s,t,device,c);
    mass(dev);mass(a);dev.actual();binary(dev.tickets(),|x|dev.vote(x));binary(ys,f);
    strata(cells,a.tickets(),a.opened(),ys,pack,s,t);
    assert(s*device<=s*w && t*target<=t*weight(ys)) by(nonlinear_arith)
        requires device<=w, target<=weight(ys);
}
}
