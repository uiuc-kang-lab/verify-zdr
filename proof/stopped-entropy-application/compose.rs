use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::Hash,noise_nk::Primitives,nitro_client::Initiator};
use confined_producer::Producer;
use crate::{accounting as g,bridge::{self as b,Projection,Bank,Cells,Packets},joint::finite_oracle::{Law,weight,expectation},
    marginal::{self,balances,projected},population as pop,portable::{self,Family,Observation},
    schedule::{self as s,End,Program,Native}};
verus! {
pub struct Ticket{
    pub cell:int,pub link:int,pub endpoint:int,pub entropy:int,pub raw:Seq<Option<Native>>,
}
pub enum Bill{Model,Execution,Entropy(g::Cause),Residual}
pub type Risk=Seq<g::Pair>;
pub open spec fn idx_cell(z:Ticket)->int{z.cell}
pub open spec fn idx_link(z:Ticket)->int{z.link}
pub open spec fn idx_end(z:Ticket)->int{z.endpoint}
pub open spec fn idx_entropy(z:Ticket)->int{z.entropy}
pub open spec fn issued<V,P:Primitives,N:Initiator,H:Handler>(y:Bank<V,P,N,H>,f:Family<V>)->Observation<V>{
    (y.prefix,Some(portable::encode(y.history(portable::observer(f)))))
}
pub open spec fn cause(model:nat,bank:nat,x_diff:bool,h:Option<g::Cause>)->Option<Bill>{
    if model!=0{Some(Bill::Model)}else if bank!=0{Some(Bill::Execution)}
    else if h.is_some(){Some(Bill::Entropy(h.unwrap()))}else if x_diff{Some(Bill::Residual)}else{None}
}
pub proof fn allocation(c:g::Cause)
    ensures cause(1,1,true,Some(c))==Some(Bill::Model),cause(0,1,true,Some(c))==Some(Bill::Execution),
        cause(0,0,true,Some(c))==Some(Bill::Entropy(c)),cause(0,0,true,None)==Some(Bill::Residual),
        cause(0,0,false,None).is_none(),
{}
pub open spec fn unit(x:Option<Bill>)->nat{if x.is_some(){1}else{0}}
pub open spec fn delta<V>(x:Observation<V>,y:Observation<V>)->bool{x.1.is_none() || y.1.is_none() || x!=y}
pub open spec fn ok<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,cells:Cells<P,N,Producer<'a,F>>,
    links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,risk:Law<Risk>,plan:Program,z:Ticket)->bool{
    &&& 0<=z.cell<cells.len() && 0<=z.link<links.len() && 0<=z.endpoint<right.len() && 0<=z.entropy<risk.len()
    &&& cells[z.cell].1>0 && links[z.link].1>0
    &&& cells[z.cell].0.target==links[z.link].0.0
    &&& 0<=links[z.link].0.1<left.len() && 0<=links[z.link].0.0<ys.len()
    &&& {
        let x=left[links[z.link].0.1].0;let y=right[z.endpoint].0;
        &&& y.returns==s::simulate(plan,y.hist)
        &&& s::tape(plan,x.hist,z.raw)
        &&& risk[z.entropy].0==s::events(plan,x,y,z.raw,plan.len())
    }
}
pub open spec fn bypass<V,P:Primitives,N:Initiator,H:Handler>(
    ys:Law<Bank<V,P,N,H>>,pack:Packets,cells:Law<b::Cell<b::Noisy<P,N,H>>>,links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,f:Family<V>,z:Ticket)->bool{
    let c=cells[z.cell].0;let k=links[z.link].0;
    !b::active(c,pack) ==> issued(ys[k.0].0,f)==s::observation(left[k.1].0)
         && s::observation(left[k.1].0)==s::observation(right[z.endpoint].0)
}
pub proof fn preserved_cut<V,P:Primitives,N:Initiator,H:Handler>(ys:Law<Bank<V,P,N,H>>,pack:Packets,
    cells:Law<b::Cell<b::Noisy<P,N,H>>>,links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,f:Family<V>,z:Ticket)
    requires bypass(ys,pack,cells,links,left,right,f,z),!b::active(cells[z.cell].0,pack),
    ensures ({
        let k=links[z.link].0;let original=issued(ys[k.0].0,f);
        &&& s::observation(left[k.1].0)==original && s::observation(right[z.endpoint].0)==original
    }),
{}
pub proof fn same_program<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,cells:Cells<P,N,Producer<'a,F>>,
    links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,risk:Law<Risk>,plan:Program,z:Ticket)
    requires ok(a,ys,cells,links,left,right,risk,plan,z),
    ensures right[z.endpoint].0.returns==s::simulate(plan,right[z.endpoint].0.hist),
{}
pub open spec fn bill<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,cells:Cells<P,N,Producer<'a,F>>,
    links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,risk:Law<Risk>,proj:g::Project,excluded:bool,f:Family<V>,z:Ticket)->Option<Bill>{
    let c=cells[z.cell].0;let k=links[z.link].0;let x=s::observation(left[k.1].0);let y=s::observation(right[z.endpoint].0);
    if !b::active(c,pack){None}else{cause(b::loss::<V,P,N,D,F>(a.observer,ys,pack,c),
          pop::uncovered(ys[k.0].0,x,f),delta(x,y),g::first(risk[z.entropy].0,proj,excluded))}
}
pub open spec fn mapped<X,Y>(d:Law<X>,f:spec_fn(X)->Y)->Law<Y>{d.map(|i:int,z:(X,nat)|(f(z.0),z.1))}
pub proof fn mapped_weight<X,Y>(d:Law<X>,f:spec_fn(X)->Y)
    ensures weight(d)==weight(mapped(d,f)),decreases d.len(),
{
    if d.len()>0{mapped_weight(d.drop_last(),f);assert(mapped(d,f).drop_last() =~= mapped(d.drop_last(),f));}
}
pub proof fn local<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,cells:Cells<P,N,Producer<'a,F>>,
    links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,risk:Law<Risk>,plan:Program,proj:g::Project,exclude:bool,f:Family<V>,z:Ticket)
    requires a.observer==portable::observer(f),s::ready(plan),ok(a,ys,cells,links,left,right,risk,plan,z),bypass(ys,pack,cells,links,left,right,f,z),b::covered(a,ys,pack,cells[z.cell].0),
    ensures ({
        let c=cells[z.cell].0;let x=a.vote(a.tickets()[c.source].0);let y=s::observation(right[z.endpoint].0);
        let v=unit(bill::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,proj,exclude,f,z));
        &&& x<=pop::score(y,f,false)+v && pop::score(y,f,true)<=x+v
        &&& g::admitted(risk[z.entropy].0)
        &&& {
            let x=left[links[z.link].0.1].0;let endpoint=right[z.endpoint].0;
            forall|i:int|0<=i<plan.len() && s::meet(x,endpoint,(#[trigger]plan[i]).at) ==> {
                let seen=s::events(plan,x,endpoint,z.raw,(i+1) as nat);
                seen.last()==s::pair(s::read(z.raw[i].unwrap()),endpoint.returns[i].unwrap())
            }
        }
    }),
{
    let c=cells[z.cell].0;let k=links[z.link].0;let x=left[k.1].0;let y=right[z.endpoint].0;
    b::local::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,c);portable::outer(ys[k.0].0,f);
    s::within(plan,x,y,z.raw,plan.len());
    assert forall|i:int|0<=i<plan.len() && s::meet(x,y,(#[trigger]plan[i]).at) implies
        s::events(plan,x,y,z.raw,(i+1) as nat).last()==s::pair(s::read(z.raw[i].unwrap()),y.returns[i].unwrap())
    by {s::co_registered(plan,x,y,z.raw,i);}
    g::common(risk[z.entropy].0,proj,exclude);
}
pub proof fn complete<'a,S,V,I,A,B,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    dev:Projection<S,V,I,A,B,T>,a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,
    pack:Packets,cells:Cells<P,N,Producer<'a,F>>,scale:nat,model_scale:nat,epsilon:nat,lc:nat,rc:nat,arms:nat,
    links:Law<pop::Link>,left:Law<End<V>>,physical_scale:nat,right:Law<End<V>>,final_scale:nat,risk:Law<Risk>,
    plan:Program,proj:g::Project,exclude:bool,f:Family<V>,rows:Law<Ticket>)
    requires dev.prefix==a.prefix,dev.observer==a.observer,dev.show==a.show,dev.horizon==a.horizon,
        a.observer==portable::observer(f),scale>0,model_scale>0,physical_scale>0,final_scale>0,s::ready(plan),
        pop::link_ok(links,ys,mapped(left,|e|s::observation(e)),model_scale,physical_scale),
        ({
            let w=a.prefix.total()*crate::joint::finite_oracle::power(2,a.horizon.bits());let cost=b::cost(a,epsilon,lc,rc,arms);
            &&& weight(crate::app::experiment(a.prefix,a.own,a.machine,a.sample,a.observer.viewer(a.show),a.horizon))==w
            &&& weight(crate::app::experiment(dev.prefix,dev.own,dev.machine,dev.sample,dev.observer.viewer(dev.show),dev.horizon))==w
            &&& a.votes()<=dev.votes()+cost && dev.votes()<=a.votes()+cost
        }),
        balances(cells,|z|b::source(z),a.tickets(),scale),balances(cells,|z|b::target(z),ys,model_scale),
        balances(cells,|z|b::matched(z),a.opened(),scale),balances(cells,|z|b::packet(z),pack,scale),
        forall|i:int|0<=i<cells.len() && (#[trigger]cells[i]).1>0 ==> b::covered(a,ys,pack,cells[i].0),
        balances(rows,|z|idx_cell(z),cells,1),balances(rows,|z|idx_link(z),links,1),
        balances(rows,|z|idx_end(z),right,final_scale),balances(rows,|z|idx_entropy(z),risk,1),
        forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> (ok(a,ys,cells,links,left,right,risk,plan,rows[i].0) && bypass(ys,pack,cells,links,left,right,f,rows[i].0)),
    ensures ({
        let w=weight(rows);let d=scale*dev.votes();let ylo=final_scale*expectation(right,|e|pop::score(s::observation(e),f,false));
        let yhi=final_scale*expectation(right,|e|pop::score(s::observation(e),f,true));
        let paid=expectation(rows,|z|unit(bill::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,proj,exclude,f,z)));
        let cap=crate::app::least(w,scale*b::cost(a,epsilon,lc,rc,arms)+paid);
        &&& w==weight(cells) && w==weight(links) && w==weight(risk) && w==final_scale*weight(right)
        &&& w==scale*(a.prefix.total()*crate::joint::finite_oracle::power(2,a.horizon.bits()))
        &&& w==physical_scale*weight(left)
        &&& paid<=w && d<=ylo+cap && yhi<=d+cap
        &&& d+(w-ylo)<=w+cap && yhi+(w-d)<=w+cap
    })
{
    let old=mapped(left,|e|s::observation(e));
    pop::complete::<S,V,I,A,B,R,C,T,P,N,D,F>(dev,a,ys,pack,cells,scale,model_scale,epsilon,lc,rc,arms,links,old,physical_scale,f);
    b::application::<S,V,I,A,B,R,C,T,P,N,D,F>(dev,a,ys,pack,cells,scale,model_scale,epsilon,lc,rc,arms);
    let test=|t|a.vote(t);
    let saved=|c:b::Cell<b::Noisy<P,N,Producer<'a,F>>>|test(a.tickets()[c.source].0);
    let refval=|z:Ticket|saved(cells[z.cell].0);
    let lo=|e:End<V>|pop::score(s::observation(e),f,false);
    let hi=|e:End<V>|pop::score(s::observation(e),f,true);
    let low=|z:Ticket|lo(right[z.endpoint].0);let high=|z:Ticket|hi(right[z.endpoint].0);
    let u=|z|unit(bill::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,proj,exclude,f,z));
    assert forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 implies ({
        let z=rows[i].0;refval(z)<=low(z)+u(z) && high(z)<=refval(z)+u(z)
    }) by {
        let z=rows[i].0;local::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,plan,proj,exclude,f,z);
    }
    // Bind the two signed orientations independently to the same unit charge.
    one_side(rows,refval,low,u);one_side(rows,high,refval,u);
    projected(cells,|c|b::source(c),a.tickets(),scale,test,saved);a.actual();
    projected(rows,|z|idx_cell(z),cells,1,saved,refval);
    projected(rows,|z|idx_end(z),right,final_scale,lo,low);projected(rows,|z|idx_end(z),right,final_scale,hi,high);
    population_weight(rows,|z|idx_cell(z),cells,1);population_weight(rows,|z|idx_link(z),links,1);
    population_weight(rows,|z|idx_entropy(z),risk,1);population_weight(rows,|z|idx_end(z),right,final_scale);mapped_weight(left,|e|s::observation(e));
    b::binary(rows,u);b::binary(right,hi);b::binary(right,lo);
    let r=a.votes();let d=dev.votes();let c=b::cost(a,epsilon,lc,rc,arms);let paid=expectation(rows,u);
    let bot=final_scale*expectation(right,lo);let top=final_scale*expectation(right,hi);
    assert(scale*d<=bot+scale*c+paid && top<=scale*d+scale*c+paid) by(nonlinear_arith)
        requires scale*r<=bot+paid,top<=scale*r+paid,r<=d+c,d<=r+c;
    assert(top<=weight(rows)) by(nonlinear_arith) requires top==final_scale*expectation(right,hi),expectation(right,hi)<=weight(right),weight(rows)==final_scale*weight(right);
}
pub proof fn one_side<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,u:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> f(rows[i].0)<=g(rows[i].0)+u(rows[i].0),
    ensures expectation(rows,f)<=expectation(rows,g)+expectation(rows,u),decreases rows.len(),
{
    if rows.len()>0{
        assert forall|i:int|0<=i<rows.drop_last().len() && (#[trigger]rows.drop_last()[i]).1>0
            implies f(rows.drop_last()[i].0)<=g(rows.drop_last()[i].0)+u(rows.drop_last()[i].0) by {assert(rows.drop_last()[i]==rows[i]);}
        one_side(rows.drop_last(),f,g,u);let (x,k)=rows.last();assert(rows[rows.len()-1]==rows.last());
        assert(k*f(x)<=k*g(x)+k*u(x)) by(nonlinear_arith) requires k==0 || f(x)<=g(x)+u(x);
    }
}
pub proof fn population_weight<X,Y>(rows:Law<X>,pick:spec_fn(X)->int,ys:Law<Y>,scale:nat)
    requires balances(rows,pick,ys,scale),forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> pick(rows[i].0)>=0,
    ensures weight(rows)==scale*weight(ys),
{
    let a=|_:X|1nat;let b=|_:Y|1nat;projected(rows,pick,ys,scale,b,a);
    crate::joint::finite_oracle::constant(rows,a,1);crate::joint::finite_oracle::constant(ys,b,1);
}
pub open spec fn original(risk:Law<Risk>)->Seq<g::Row>{
    risk.map(|_:int,z:(Risk,nat)|g::Row{events:z.0,weight:z.1,active:true})
}
pub open spec fn charge(h:Risk,proj:g::Project,exclude:bool,which:spec_fn(g::Cause)->bool)->nat{
    match g::first(h,proj,exclude){Some(c)=>if which(c){1}else{0},None=>0}
}
pub proof fn raw_cost(risk:Law<Risk>,proj:g::Project,exclude:bool,which:spec_fn(g::Cause)->bool)
    ensures g::charged(original(risk),proj,exclude,which)==expectation(risk,|h|charge(h,proj,exclude,which)),decreases risk.len(),
{
    if risk.len()>0{
        raw_cost(risk.drop_last(),proj,exclude,which);
        assert(original(risk).drop_last() =~= original(risk.drop_last()));
    }
}
// Each paid cause is a subset of that original first-cause measure on the FULL horizon law.
pub proof fn attribution<'a,S,V,I,R,C,T,P:Primitives,N:Initiator,D:Hash,F:FnMut()->bool>(
    a:Projection<S,V,I,R,C,T>,ys:Law<Bank<V,P,N,Producer<'a,F>>>,pack:Packets,cells:Cells<P,N,Producer<'a,F>>,
    links:Law<pop::Link>,left:Law<End<V>>,right:Law<End<V>>,risk:Law<Risk>,proj:g::Project,exclude:bool,f:Family<V>,
    rows:Law<Ticket>,which:spec_fn(g::Cause)->bool)
    requires balances(rows,|z|idx_entropy(z),risk,1),
        forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> rows[i].0.entropy>=0,
    ensures ({
        let counted=|z:Ticket|match bill::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,proj,exclude,f,z){
            Some(Bill::Entropy(c))=>if which(c){1nat}else{0nat},_=>0};
        expectation(rows,counted)<=g::charged(original(risk),proj,exclude,which)
    })
{
    let raw=|h|charge(h,proj,exclude,which);
    let prev=|z:Ticket|raw(risk[z.entropy].0);
    let paid=|z:Ticket|match bill::<S,V,I,R,C,T,P,N,D,F>(a,ys,pack,cells,links,left,right,risk,proj,exclude,f,z){
            Some(Bill::Entropy(c))=>if which(c){1nat}else{0nat},_=>0};
    let zero=|_:Ticket|0nat;
    raw_cost(risk,proj,exclude,which);projected(rows,|z|idx_entropy(z),risk,1,raw,prev);
    one_side(rows,paid,prev,zero);crate::joint::finite_oracle::constant(rows,zero,0);
}
}
