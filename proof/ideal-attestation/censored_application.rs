// Terminal observations include the public trace in progress at an actual stop.
pub mod censored_application {
use super::*;
use causal_coin_tree::{fair,fair_support,Tape};
use closed_public_application::guarantee;
use device_prefix::{normalized,projects,Own,endpoints::{End,Prefix}};
use measured_application::{self as app,Transcript,Viewer};
use measured_history_overlap as cells;
use trial_sampling::{Sampling,Horizon,tickets,ticket_weight};
verus! {
pub struct Partial<V,P,Z>{pub completed_prefix:Seq<V>,pub completed_suffix:History<P>,pub observed:Z}
pub enum Outcome<V,P,Z>{Complete(Transcript<V,P>),Interrupted(Partial<V,P,Z>)}
pub type Read<X,V,P,Z>=spec_fn(X)->Outcome<V,P,Z>;
pub type Lower<V>=Seq<(Seq<V>,nat,nat)>;
pub type Stop<S,V,P,Z>=spec_fn((End<S,V>,Tape))->Option<Partial<V,P,Z>>;

pub open spec fn eligible<V,P,Z>(o:Outcome<V,P,Z>,open:cells::Select<V>)->Option<Seq<V>>{
    match o{Outcome::Complete(t)=>if !open(t.0) && t.1.len()==0{Some(t.0)}else{None},Outcome::Interrupted(_)=>None}
}
pub open spec fn ballot<V,P,Z>(o:Outcome<V,P,Z>,done:spec_fn(Seq<V>,History<P>)->bool,
    stopped:spec_fn(Partial<V,P,Z>)->bool)->bool{
    match o{Outcome::Complete(t)=>done(t.0,t.1),Outcome::Interrupted(part)=>stopped(part)}
}
pub open spec fn accepted<X>(rows:Law<X>,vote:spec_fn(X)->bool)->nat{
    expectation(rows,|x:X|if vote(x){1nat}else{0nat})
}
pub type Tag<X,K>=spec_fn(X)->Option<Seq<K>>;
pub open spec fn rows_in_cells<X,K>(xs:Law<X>,tag:Tag<X,K>)->Law<End<X,K>> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{
        let prev=rows_in_cells(xs.drop_last(),tag);let(x,w)=xs.last();
        match tag(x){Some(k)=>prev.push(((x,k),w)),None=>prev}
    }
}
pub proof fn certified_count<X,K>(rows:Law<X>,tag:Tag<X,K>,key:Seq<K>)
    ensures cells::count(rows_in_cells(rows,tag),key)==expectation(rows,|x:X|if tag(x)==Some(key){1nat}else{0nat}),
    decreases rows.len(),
{
    if rows.len()>0{
        let prev=rows.drop_last();let(x,w)=rows.last();let before=rows_in_cells(prev,tag);
        certified_count(prev,tag,key);
        if let Some(k)=tag(x){
            let after=before.push(((x,k),w));assert(after.drop_last() =~= before);assert(after.last()==((x,k),w));
        }
    }
}
pub open spec fn bounds<X,K>(rows:Law<X>,tag:Tag<X,K>,claims:Lower<K>,left:bool)->bool{
    forall|i:int|0<=i<claims.len() ==> ({
        let (k,a,b)=#[trigger]claims[i];
        (if left{a}else{b})<=cells::count(rows_in_cells(rows,tag),k)
    })
}
pub open spec fn consistent<X,K>(rows:Law<X>,tag:Tag<X,K>,vote:spec_fn(X)->bool,test:cells::Select<K>)->bool{
    forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> match tag(rows[i].0){
        Some(k)=>vote(rows[i].0)==test(k),None=>true
    }
}
pub open spec fn closed_tag<X,V,P,Z>(read:Read<X,V,P,Z>,open:cells::Select<V>)->Tag<X,V>{
    |x:X|eligible(read(x),open)
}
pub open spec fn counts<X,V,P,Z>(rows:Law<X>,read:Read<X,V,P,Z>,open:cells::Select<V>,claims:Lower<V>,left:bool)->bool{
    bounds(rows,closed_tag(read,open),claims,left)
}
pub open spec fn agrees<X,V,P,Z>(rows:Law<X>,read:Read<X,V,P,Z>,vote:spec_fn(X)->bool,
    open:cells::Select<V>,test:cells::Select<V>)->bool{
    consistent(rows,closed_tag(read,open),vote,test)
}
pub open spec fn keys<V>(claims:Lower<V>)->cells::Keys<V>{claims.map(|_:int,c:(Seq<V>,nat,nat)|c.0)}
pub open spec fn credit<V>(claims:Lower<V>,select:cells::Select<V>)->nat decreases claims.len(){
    if claims.len()==0{0}else{
        let (k,a,b)=claims.last();credit(claims.drop_last(),select)+if select(k){if a<b{a}else{b}}else{0nat}
    }
}
pub open spec fn common<V>(claims:Lower<V>)->nat{credit(claims,|_:Seq<V>|true)}
proof fn split<V>(c:Lower<V>,yes:cells::Select<V>)
    ensures common(c)==credit(c,yes)+credit(c,|h:Seq<V>|!yes(h)),decreases c.len(),
{if c.len()>0{split(c.drop_last(),yes);}}
proof fn lower<X,V>(xs:Law<X>,tag:Tag<X,V>,c:Lower<V>,left:bool,sel:cells::Select<V>)
    requires bounds(xs,tag,c,left),
    ensures credit(c,sel)<=cells::per_history(rows_in_cells(xs,tag),keys(c),sel),decreases c.len(),
{
    if c.len()>0{
        let prev=c.drop_last();let k=c.last().0;
        assert forall|i:int|0<=i<prev.len() implies ({
            let(t,a,b)=#[trigger]prev[i];(if left{a}else{b})<=cells::count(rows_in_cells(xs,tag),t)
        }) by{assert(prev[i]==c[i]);}
        lower(xs,tag,prev,left,sel);
        assert(c.last()==c[c.len()-1]);assert(keys(c).drop_last() =~= keys(prev));assert(keys(c).last()==k);
    }
}
// This proof looks at each positive occurrence, including all interrupted occurrences,
// when it counts the real ballot of the source record.
proof fn classified<X,V>(xs:Law<X>,tag:Tag<X,V>,vote:spec_fn(X)->bool,
    test:cells::Select<V>,ks:cells::Keys<V>)
    requires consistent(xs,tag,vote,test),
    ensures ({
        let closed=rows_in_cells(xs,tag);let yes=cells::inside(ks,test);let no=cells::inside(ks,|k:Seq<V>|!test(k));
        &&& cells::total_where(closed,yes)<=accepted(xs,vote)
        &&& accepted(xs,vote)+cells::total_where(closed,no)<=weight(xs)
    }),decreases xs.len(),
{
    if xs.len()==0{return;}
    let prev=xs.drop_last();let (x,w)=xs.last();let past=rows_in_cells(prev,tag);
    assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies match tag(prev[i].0){
        Some(k)=>vote(prev[i].0)==test(k),None=>true
    } by{assert(prev[i]==xs[i]);}
    classified(prev,tag,vote,test,ks);
    assert(xs.last()==xs[xs.len()-1]);
    if let Some(k)=tag(x){
        let now=past.push(((x,k),w));assert(now.drop_last() =~= past);assert(now.last()==((x,k),w));
        if w>0{assert(vote(x)==test(k));}
        assert(w==0 || vote(x)==test(k));
    }
}
// Lower weights have the same whole-experiment ticket units as the two input populations.
pub proof fn classified_source<X,Y,V>(left:Law<X>,right:Law<Y>,lr:Tag<X,V>,rr:Tag<Y,V>,
    lv:spec_fn(X)->bool,rv:spec_fn(Y)->bool,test:cells::Select<V>,c:Lower<V>,w:nat)
    requires weight(left)==w,weight(right)==w,keys(c).no_duplicates(),bounds(left,lr,c,true),bounds(right,rr,c,false),
        consistent(left,lr,lv,test),consistent(right,rr,rv,test),
    ensures guarantee(accepted(left,lv),accepted(right,rv),w,w,common(c),1),
{
    let no=|k:Seq<V>|!test(k);let a=credit(c,test);let b=credit(c,no);let ks=keys(c);
    split(c,test);
    lower(left,lr,c,true,test);lower(left,lr,c,true,no);
    lower(right,rr,c,false,test);lower(right,rr,c,false,no);
    let x=rows_in_cells(left,lr);let y=rows_in_cells(right,rr);
    cells::group(x,ks,test);cells::group(x,ks,no);cells::group(y,ks,test);cells::group(y,ks,no);
    classified(left,lr,lv,test,ks);classified(right,rr,rv,test,ks);
    assert(a<=accepted(left,lv) && accepted(left,lv)+b<=w);
    assert(a<=accepted(right,rv) && accepted(right,rv)+b<=w);
}
proof fn append_values<X>(seen:Law<X>,rest:Law<X>,f:spec_fn(X)->nat)
    ensures expectation(seen+rest,f)==expectation(seen,f)+expectation(rest,f),
        weight(seen+rest)==weight(seen)+weight(rest),decreases rest.len(),
{
    if rest.len()==0{assert(seen+rest =~= seen);}else{
        assert((seen+rest).drop_last() =~= seen+rest.drop_last());assert((seen+rest).last()==rest.last());
        append_values(seen,rest.drop_last(),f);
    }
}
pub proof fn lift_bounds<X,K>(seen:Law<X>,rest:Law<X>,tag:Tag<X,K>,claims:Lower<K>,left:bool)
    requires bounds(seen,tag,claims,left),
    ensures bounds(seen+rest,tag,claims,left),weight(seen+rest)==weight(seen)+weight(rest),
{
    append_values(seen,rest,|_:X|1nat);
    assert forall|i:int|0<=i<claims.len() implies ({
        let(k,a,b)=#[trigger]claims[i];(if left{a}else{b})<=cells::count(rows_in_cells(seen+rest,tag),k)
    }) by{
        let k=claims[i].0;let f=|x:X|if tag(x)==Some(k){1nat}else{0nat};
        certified_count(seen+rest,tag,k);certified_count(seen,tag,k);append_values(seen,rest,f);
        assert((if left{claims[i].1}else{claims[i].2})<=cells::count(rows_in_cells(seen,tag),k));
    }
}
proof fn subset_arm<X,K>(seen:Law<X>,rest:Law<X>,tag:Tag<X,K>,vote:spec_fn(X)->bool,test:cells::Select<K>,c:Lower<K>,left:bool)
    requires keys(c).no_duplicates(),bounds(seen,tag,c,left),consistent(seen,tag,vote,test),
    ensures credit(c,test)<=accepted(seen+rest,vote),
        accepted(seen+rest,vote)+credit(c,|k:Seq<K>|!test(k))<=weight(seen+rest),
        weight(seen+rest)==weight(seen)+weight(rest),
{
    let reject=|k:Seq<K>|!test(k);let ks=keys(c);let rows=rows_in_cells(seen,tag);
    lower(seen,tag,c,left,test);lower(seen,tag,c,left,reject);cells::group(rows,ks,test);cells::group(rows,ks,reject);
    classified(seen,tag,vote,test,ks);
    let never=|_:X|None::<Seq<K>>;assert(consistent(rest,never,vote,test));classified(rest,never,vote,test,ks);
    assert(accepted(rest,vote)<=weight(rest));
    append_values(seen,rest,|x:X|if vote(x){1nat}else{0nat});
}
pub proof fn witness_populations<X,Y,K>(ls:Law<X>,lu:Law<X>,rs:Law<Y>,ru:Law<Y>,lt:Tag<X,K>,rt:Tag<Y,K>,
    lv:spec_fn(X)->bool,rv:spec_fn(Y)->bool,test:cells::Select<K>,c:Lower<K>,w:nat)
    requires weight(ls)+weight(lu)==w,weight(rs)+weight(ru)==w,keys(c).no_duplicates(),
        bounds(ls,lt,c,true),bounds(rs,rt,c,false),consistent(ls,lt,lv,test),consistent(rs,rt,rv,test),
    ensures ({let x=ls+lu;let y=rs+ru;
        &&& weight(x)==w && weight(y)==w && guarantee(accepted(x,lv),accepted(y,rv),w,w,common(c),1)
        &&& bounds(x,lt,c,true) && bounds(y,rt,c,false)
    }),
{
    split(c,test);subset_arm(ls,lu,lt,lv,test,c,true);subset_arm(rs,ru,rt,rv,test,c,false);
    lift_bounds(ls,lu,lt,c,true);lift_bounds(rs,ru,rt,c,false);
}
pub proof fn source<X,Y,V,P,Z>(left:Law<X>,right:Law<Y>,lr:Read<X,V,P,Z>,rr:Read<Y,V,P,Z>,
    lv:spec_fn(X)->bool,rv:spec_fn(Y)->bool,open:cells::Select<V>,test:cells::Select<V>,c:Lower<V>,w:nat)
    requires weight(left)==w,weight(right)==w,keys(c).no_duplicates(),counts(left,lr,open,c,true),counts(right,rr,open,c,false),
        agrees(left,lr,lv,open,test),agrees(right,rr,rv,open,test),
    ensures guarantee(accepted(left,lv),accepted(right,rv),w,w,common(c),1),
{ classified_source(left,right,closed_tag(lr,open),closed_tag(rr,open),lv,rv,test,c,w); }
// Evidence arrival is distinct from the source's final vote. A still-running
// public prefix cannot certify a final ballot, even when its bytes coincide.
pub enum Evidence<V,P,Z>{Terminal(Outcome<V,P,Z>),OnlyPrefix(Partial<V,P,Z>)}
pub enum Cell<V,P,Z>{Closed(Seq<V>),Stopped(Partial<V,P,Z>)}
pub open spec fn terminal_tag<V,P,Z>(evidence:Evidence<V,P,Z>,gate:cells::Select<V>,admit_stop:bool)->Option<Seq<Cell<V,P,Z>>>{
    match evidence{
        Evidence::OnlyPrefix(_)=>None,
        Evidence::Terminal(Outcome::Interrupted(p))=>if admit_stop{Some(seq![Cell::Stopped(p)])}else{None},
        Evidence::Terminal(Outcome::Complete(t))=>if !gate(t.0) && t.1.len()==0{Some(seq![Cell::Closed(t.0)])}else{None},
    }
}
pub open spec fn public_tag<X,V,P,Z>(read:spec_fn(X)->Evidence<V,P,Z>,gate:cells::Select<V>,admit:bool)->Tag<X,Cell<V,P,Z>>{
    |x:X|terminal_tag(read(x),gate,admit)
}
pub open spec fn cell_vote<V,P,Z>(done:spec_fn(Seq<V>,History<P>)->bool,halted:spec_fn(Partial<V,P,Z>)->bool)
    ->cells::Select<Cell<V,P,Z>>
{
    |key:Seq<Cell<V,P,Z>>|key.len()==1 && match key[0]{Cell::Closed(h)=>done(h,Seq::empty()),Cell::Stopped(p)=>halted(p)}
}
pub open spec fn truthful<X,V,P,Z>(rows:Law<X>,record:spec_fn(X)->Evidence<V,P,Z>,vote:spec_fn(X)->bool,
    done:spec_fn(Seq<V>,History<P>)->bool,halted:spec_fn(Partial<V,P,Z>)->bool)->bool{
    forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> match record(rows[i].0){
        Evidence::Terminal(o)=>vote(rows[i].0)==ballot(o,done,halted),Evidence::OnlyPrefix(_)=>true
    }
}
pub proof fn visible_ballot<X,V,P,Z>(rows:Law<X>,record:spec_fn(X)->Evidence<V,P,Z>,vote:spec_fn(X)->bool,
    gate:cells::Select<V>,done:spec_fn(Seq<V>,History<P>)->bool,halted:spec_fn(Partial<V,P,Z>)->bool,admit_stop:bool)
    requires truthful(rows,record,vote,done,halted),
    ensures consistent(rows,public_tag(record,gate,admit_stop),vote,cell_vote(done,halted)),
{
    assert forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 implies match terminal_tag(record(rows[i].0),gate,admit_stop){
        Some(k)=>vote(rows[i].0)==cell_vote(done,halted)(k),None=>true
    } by{
        let x=rows[i].0;
        if let Evidence::Terminal(o)=record(x){
            assert(vote(x)==ballot(o,done,halted));
            match o{
                Outcome::Complete(t)=>{if t.1.len()==0{assert(t.1 =~= Seq::empty());}
                    let k=seq![Cell::<V,P,Z>::Closed(t.0)];assert(k.len()==1 && k[0]==Cell::Closed(t.0));},
                Outcome::Interrupted(p)=>{let k=seq![Cell::Stopped(p)];assert(k.len()==1 && k[0]==Cell::Stopped(p));}
            }
        }
    }
}
pub proof fn native<X,Y,V,P,Z>(left:Law<X>,right:Law<Y>,lr:spec_fn(X)->Evidence<V,P,Z>,rr:spec_fn(Y)->Evidence<V,P,Z>,
    lv:spec_fn(X)->bool,rv:spec_fn(Y)->bool,gate:cells::Select<V>,done:spec_fn(Seq<V>,History<P>)->bool,
    halted:spec_fn(Partial<V,P,Z>)->bool,admit_stop:bool,c:Lower<Cell<V,P,Z>>,w:nat)
    requires weight(left)==w,weight(right)==w,keys(c).no_duplicates(),
        bounds(left,public_tag(lr,gate,admit_stop),c,true),bounds(right,public_tag(rr,gate,admit_stop),c,false),
        truthful(left,lr,lv,done,halted),truthful(right,rr,rv,done,halted),
    ensures guarantee(accepted(left,lv),accepted(right,rv),w,w,common(c),1),
{
    visible_ballot(left,lr,lv,gate,done,halted,admit_stop);visible_ballot(right,rr,rv,gate,done,halted,admit_stop);
    classified_source(left,right,public_tag(lr,gate,admit_stop),public_tag(rr,gate,admit_stop),
        lv,rv,cell_vote(done,halted),c,w);
}
pub open spec fn observed<S,V,I,X,C,P,U,A,Z>(p:Prefix<S,V,I>,w:World<X,C,P,U,A>,s:Sampling<End<S,V>,X,C>,
    v:Viewer<V,P,U,A>,h:Horizon,cut:Stop<S,V,P,Z>)->Read<(End<S,V>,Tape),V,P,Z>{
    |ticket:(End<S,V>,Tape)|match cut(ticket){
        Some(part)=>Outcome::Interrupted(part),None=>Outcome::Complete(app::record(p,w,s,v,h,ticket))
    }
}
pub open spec fn experiment<S,V,I,X,C,P,U,A,Z>(p:Prefix<S,V,I>,own:Own<S,I,V>,w:World<X,C,P,U,A>,s:Sampling<End<S,V>,X,C>,
    v:Viewer<V,P,U,A>,h:Horizon,cut:Stop<S,V,P,Z>)->Law<Outcome<V,P,Z>>{
    pushforward(tickets(p.actual(own),h.bits()),observed(p,w,s,v,h,cut))
}
pub open spec fn readout<V,P,U,A,Z>(v:Viewer<V,P,U,A>,stop_vote:spec_fn(Partial<V,P,Z>)->bool)->spec_fn(Outcome<V,P,Z>)->bool{
    |o:Outcome<V,P,Z>|ballot(o,v.test,stop_vote)
}
pub open spec fn identity<V,P,Z>()->Read<Outcome<V,P,Z>,V,P,Z>{|o:Outcome<V,P,Z>|o}
proof fn valid_ballot<V,P,U,A,Z>(xs:Law<Outcome<V,P,Z>>,v:Viewer<V,P,U,A>,stop_vote:spec_fn(Partial<V,P,Z>)->bool,
    gate:cells::Select<V>)
    ensures agrees(xs,identity(),readout(v,stop_vote),gate,|k:Seq<V>|(v.test)(k,Seq::empty())),
{
    assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies match eligible(xs[i].0,gate){
        Some(k)=>readout(v,stop_vote)(xs[i].0)==(v.test)(k,Seq::empty()),None=>true
    } by{
        if let Outcome::Complete(t)=xs[i].0{if t.1.len()==0{assert(t.1 =~= Seq::empty());}}
    }
}
proof fn law_weight<X,Y>(xs:Law<X>,f:spec_fn(X)->Y)
    ensures weight(pushforward(xs,f))==weight(xs),
{
    let one=|_:Y|1nat;weighted_push(xs,f,one);
    finite_oracle::constant(xs,|x:X|one(f(x)),1);finite_oracle::constant(pushforward(xs,f),one,1);
}
pub open spec fn finished<V,P,Z>(xs:Law<Outcome<V,P,Z>>)->Law<Transcript<V,P>> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{let (o,w)=xs.last();let prev=finished(xs.drop_last());
        match o{Outcome::Complete(t)=>prev.push((t,w)),Outcome::Interrupted(_)=>prev}}
}
pub open spec fn residual<V,P,Z>(xs:Law<Outcome<V,P,Z>>)->Law<Partial<V,P,Z>> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{let (o,w)=xs.last();let prev=residual(xs.drop_last());
        match o{Outcome::Complete(_)=>prev,Outcome::Interrupted(part)=>prev.push((part,w))}}
}
pub proof fn decompose<V,P,U,A,Z>(xs:Law<Outcome<V,P,Z>>,v:Viewer<V,P,U,A>,halted:spec_fn(Partial<V,P,Z>)->bool)
    ensures weight(xs)==weight(finished(xs))+weight(residual(xs)),
        accepted(xs,readout(v,halted))==app::accept(v,finished(xs))+accepted(residual(xs),halted),
    decreases xs.len(),
{
    if xs.len()>0{let p=xs.drop_last();let(o,w)=xs.last();decompose(p,v,halted);
        match o{Outcome::Complete(t)=>{let f=finished(p).push((t,w));assert(f.last()==(t,w));assert(f.drop_last() =~= finished(p));},
            Outcome::Interrupted(z)=>{let r=residual(p).push((z,w));assert(r.last()==(z,w));assert(r.drop_last() =~= residual(p));}}
    }
}
pub proof fn measured_weight<S,V,I,X,C,P,U,A,Z>(p:Prefix<S,V,I>,own:Own<S,I,V>,arm:bool,v:Viewer<V,P,U,A>,
    w:World<X,C,P,U,A>,s:Sampling<End<S,V>,X,C>,h:Horizon,cut:Stop<S,V,P,Z>)
    requires normalized(p.kernel,p.width),projects(p.kernel,own,arm),
    ensures weight(experiment(p,own,w,s,v,h,cut))==p.total()*finite_oracle::power(2,h.bits()),
{
    p.actual_weight(own,arm);fair_support(h.bits());ticket_weight(p.actual(own),h.bits());
    law_weight(tickets(p.actual(own),h.bits()),observed(p,w,s,v,h,cut));
}
pub proof fn measured_stops<S,V,I,X,Y,C,D,P,U,A,Z>(p:Prefix<S,V,I>,l:Own<S,I,V>,r:Own<S,I,V>,v:Viewer<V,P,U,A>,
    wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,sl:Sampling<End<S,V>,X,C>,sr:Sampling<End<S,V>,Y,D>,h:Horizon,
    lc:Stop<S,V,P,Z>,rc:Stop<S,V,P,Z>,halted:spec_fn(Partial<V,P,Z>)->bool,admit:bool,c:Lower<Cell<V,P,Z>>)
    requires normalized(p.kernel,p.width),projects(p.kernel,l,true),projects(p.kernel,r,false),keys(c).no_duplicates(),
        bounds(experiment(p,l,wl,sl,v,h,lc),public_tag(|o:Outcome<V,P,Z>|Evidence::Terminal(o),p.handoff,admit),c,true),
        bounds(experiment(p,r,wr,sr,v,h,rc),public_tag(|o:Outcome<V,P,Z>|Evidence::Terminal(o),p.handoff,admit),c,false),
    ensures ({
        let a=experiment(p,l,wl,sl,v,h,lc);let b=experiment(p,r,wr,sr,v,h,rc);
        let w=p.total()*finite_oracle::power(2,h.bits());let vote=readout(v,halted);
        &&& weight(a)==w && weight(b)==w && guarantee(accepted(a,vote),accepted(b,vote),w,w,common(c),1)
        &&& accepted(a,vote)==app::accept(v,finished(a))+accepted(residual(a),halted)
        &&& accepted(b,vote)==app::accept(v,finished(b))+accepted(residual(b),halted)
        &&& weight(finished(a))+weight(residual(a))==w && weight(finished(b))+weight(residual(b))==w
    }),
{
    let a=experiment(p,l,wl,sl,v,h,lc);let b=experiment(p,r,wr,sr,v,h,rc);let terminal=|o:Outcome<V,P,Z>|Evidence::Terminal(o);
    measured_weight(p,l,true,v,wl,sl,h,lc);measured_weight(p,r,false,v,wr,sr,h,rc);
    native(a,b,terminal,terminal,readout(v,halted),readout(v,halted),p.handoff,v.test,halted,admit,c,
        p.total()*finite_oracle::power(2,h.bits()));
    decompose(a,v,halted);decompose(b,v,halted);
}
pub proof fn measured<S,V,I,X,Y,C,D,P,U,A,Z>(p:Prefix<S,V,I>,l:Own<S,I,V>,r:Own<S,I,V>,v:Viewer<V,P,U,A>,
    wl:World<X,C,P,U,A>,wr:World<Y,D,P,U,A>,sl:Sampling<End<S,V>,X,C>,sr:Sampling<End<S,V>,Y,D>,h:Horizon,
    lc:Stop<S,V,P,Z>,rc:Stop<S,V,P,Z>,stop_vote:spec_fn(Partial<V,P,Z>)->bool,c:Lower<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,l,true),projects(p.kernel,r,false),keys(c).no_duplicates(),
        counts(experiment(p,l,wl,sl,v,h,lc),identity(),p.handoff,c,true),
        counts(experiment(p,r,wr,sr,v,h,rc),identity(),p.handoff,c,false),
    ensures ({
        let left=experiment(p,l,wl,sl,v,h,lc);let right=experiment(p,r,wr,sr,v,h,rc);
        let w=p.total()*finite_oracle::power(2,h.bits());let test=readout(v,stop_vote);
        &&& weight(left)==w && weight(right)==w && guarantee(accepted(left,test),accepted(right,test),w,w,common(c),1)
    }),
{
    let left=experiment(p,l,wl,sl,v,h,lc);let right=experiment(p,r,wr,sr,v,h,rc);
    let x=tickets(p.actual(l),h.bits());let y=tickets(p.actual(r),h.bits());
    fair_support(h.bits());p.actual_weight(l,true);p.actual_weight(r,false);ticket_weight(p.actual(l),h.bits());ticket_weight(p.actual(r),h.bits());
    law_weight(x,observed(p,wl,sl,v,h,lc));law_weight(y,observed(p,wr,sr,v,h,rc));
    valid_ballot(left,v,stop_vote,p.handoff);valid_ballot(right,v,stop_vote,p.handoff);
    source(left,right,identity(),identity(),readout(v,stop_vote),readout(v,stop_vote),p.handoff,
        |k:Seq<V>|(v.test)(k,Seq::empty()),c,p.total()*finite_oracle::power(2,h.bits()));
}
pub proof fn uninterrupted<S,V,I,X,C,P,U,A,Z>(p:Prefix<S,V,I>,own:Own<S,I,V>,w:World<X,C,P,U,A>,s:Sampling<End<S,V>,X,C>,
    v:Viewer<V,P,U,A>,h:Horizon,stop_vote:spec_fn(Partial<V,P,Z>)->bool)
    ensures ({
        let full=app::experiment(p,own,w,s,v,h);
        let cut=experiment(p,own,w,s,v,h,|_:(End<S,V>,Tape)|None::<Partial<V,P,Z>>);
        &&& weight(cut)==weight(full) && accepted(cut,readout(v,stop_vote))==app::accept(v,full)
    }),
{
    let ts=tickets(p.actual(own),h.bits());let never=|_:(End<S,V>,Tape)|None::<Partial<V,P,Z>>;
    let f=observed(p,w,s,v,h,never);let g=|t:(End<S,V>,Tape)|app::record(p,w,s,v,h,t);
    let a=|o:Outcome<V,P,Z>|if readout(v,stop_vote)(o){1nat}else{0nat};
    let b=|t:Transcript<V,P>|if (v.test)(t.0,t.1){1nat}else{0nat};
    weighted_push(ts,f,a);weighted_push(ts,g,b);law_weight(ts,f);law_weight(ts,g);
    assert((|t:(End<S,V>,Tape)|a(f(t))) =~= (|t:(End<S,V>,Tape)|b(g(t))));
}
}
}
