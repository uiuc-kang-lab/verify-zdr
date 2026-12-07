use vstd::prelude::*;
use crate::combination as c;
use crate::selected;
verus! {

// Each R is a live coordinate representation projected from an operand
// object. Equivalent points may have different Jacobian triples.
// A tag identifies one source invocation, even if two calls operate on
// numerically identical coordinates. Batch assigns one view to each slot.
pub enum Site {
    TableBase(nat), TableDouble(nat), TableAdd(nat,nat), TableBatch(nat,nat),
    Column(nat), RowCopy(nat,nat), RowBlind(nat,nat), RowInvert(nat,nat),
    RowAdd(nat,nat), FinalInvert, FinalInfinity,
}
#[verifier::reject_recursive_types(R)]
pub struct Coordinates<R,T> {
    pub ok:spec_fn(R)->bool, pub view:spec_fn(R)->T,
    pub generator:R, pub public:R, pub infinity:spec_fn(Site,R)->R,
    pub copy:spec_fn(Site,R)->R, pub batch:spec_fn(Site,R)->R,
    pub blind:spec_fn(Site,R)->R, pub invert:spec_fn(Site,R)->R,
    pub double:spec_fn(Site,R)->R, pub add:spec_fn(Site,R,R)->R,
}
pub open spec fn operations<R,T>(m:Coordinates<R,T>,o:c::Group<T>)->bool {
    &&& (m.ok)(m.generator) && (m.view)(m.generator)==o.generator
    &&& (m.ok)(m.public) && (m.view)(m.public)==o.public
    &&& forall|id:Site,v:R| (m.ok)(#[trigger] (m.infinity)(id,v)) && (m.view)((m.infinity)(id,v))==o.zero
    &&& forall|id:Site,v:R| (m.ok)(v) ==> (m.ok)(#[trigger] (m.copy)(id,v)) && (m.view)((m.copy)(id,v))==(m.view)(v)
    &&& forall|id:Site,v:R| (m.ok)(v) ==> (m.ok)(#[trigger] (m.batch)(id,v)) && (m.view)((m.batch)(id,v))==(m.view)(v)
    &&& forall|id:Site,v:R| (m.ok)(v) ==> (m.ok)(#[trigger] (m.blind)(id,v)) && (m.view)((m.blind)(id,v))==(m.view)(v)
    &&& forall|id:Site,v:R| (m.ok)(v) ==> (m.ok)(#[trigger] (m.invert)(id,v)) && (m.view)((m.invert)(id,v))==(o.invert)((m.view)(v))
    &&& forall|id:Site,v:R| (m.ok)(v) ==> (m.ok)(#[trigger] (m.double)(id,v)) && (m.view)((m.double)(id,v))==(o.add)((m.view)(v),(m.view)(v))
    &&& forall|id:Site,a:R,b:R| (m.ok)(a) && (m.ok)(b) ==> (m.ok)(#[trigger] (m.add)(id,a,b)) && (m.view)((m.add)(id,a,b))==(o.add)((m.view)(a),(m.view)(b))
}
pub open spec fn precompute<R,T>(m:Coordinates<R,T>,row:nat,base:R,i:nat)->R decreases i {
    if i==0 {(m.copy)(Site::TableBase(row),base)} else {(m.add)(Site::TableAdd(row,i),precompute(m,row,base,(i-1) as nat),(m.double)(Site::TableDouble(row),base))}
}
proof fn table<R,T>(m:Coordinates<R,T>,o:c::Group<T>,row:nat,v:R,i:nat)
    requires operations(m,o),(m.ok)(v)
    ensures (m.ok)(precompute(m,row,v,i)),(m.view)(precompute(m,row,v,i))==c::odd(o,(m.view)(v),i)
    decreases i
{
    if i>0 {table(m,o,row,v,(i-1) as nat);}
}
pub open spec fn row<R,T>(m:Coordinates<R,T>,s:c::State<R>,i:nat,j:nat,d:int)->c::State<R> {
    let p=selected::plan(j,s.empty,s.negative,d);
    let base=if j==0 {m.public} else {m.generator};
    let entry=(m.batch)(Site::TableBatch(j,p.slot),precompute(m,j,base,p.slot));
    let old=if p.flip {(m.invert)(Site::RowInvert(i,j),s.physical)} else {s.physical};
    let physical=if p.load {(m.blind)(Site::RowBlind(i,j),(m.copy)(Site::RowCopy(i,j),entry))} else if p.add {(m.add)(Site::RowAdd(i,j),old,entry)} else {old};
    c::State{physical,empty:p.empty,negative:p.negative}
}
pub open spec fn simulated<R,T>(m:Coordinates<R,T>,r:c::State<R>,a:c::State<T>)->bool {
    r.empty==a.empty && r.negative==a.negative && (!r.empty ==> (m.ok)(r.physical) && (m.view)(r.physical)==a.physical)
}
proof fn row_sim<R,T>(m:Coordinates<R,T>,o:c::Group<T>,r:c::State<R>,a:c::State<T>,i:nat,j:nat,d:int)
    requires operations(m,o),simulated(m,r,a),j<2,-16<d<16,d==0 || d%2==1
    ensures simulated(m,row(m,r,i,j,d),c::step(o,a,j,d))
{
    let p=selected::plan(j,r.empty,r.negative,d);
    selected::classify(j,r.empty,r.negative,d);
    if d!=0 {table(m,o,j,if j==0 {m.public} else {m.generator},p.slot);}
}
pub open spec fn raw_walk<R,T>(m:Coordinates<R,T>,q:Seq<int>,g:Seq<int>,i:nat,unused:R)->c::State<R>
    decreases q.len()+g.len()
{
    if q.len()==0 && g.len()==0 {c::State{empty:true,negative:false,physical:unused}}
    else {
        let a=raw_walk(m,c::tail(q),c::tail(g),i+1,unused);
        let start=c::State{empty:a.empty,negative:a.negative,physical: if selected::double_column(a.empty) {(m.double)(Site::Column(i),a.physical)} else {a.physical}};
        row(m,row(m,start,i,0,c::head(q)),i,1,c::head(g))
    }
}
pub open spec fn returned_point<R,T>(m:Coordinates<R,T>,q:Seq<int>,g:Seq<int>,unused:R)->R {
    let s=raw_walk(m,q,g,0,unused);
    let action=selected::finish(s.empty,s.negative);
    if action==2 {(m.infinity)(Site::FinalInfinity,s.physical)} else if action==1 {(m.invert)(Site::FinalInvert,s.physical)} else {s.physical}
}
proof fn walk_sim<R,T>(m:Coordinates<R,T>,o:c::Group<T>,q:Seq<int>,g:Seq<int>,i:nat,unused:R)
    requires operations(m,o),c::legal(q),c::legal(g)
    ensures simulated(m,raw_walk(m,q,g,i,unused),c::walk(o,q,g,(m.view)(unused)))
    decreases q.len()+g.len()
{
    if q.len()>0 || g.len()>0 {
        c::suffix(q);c::suffix(g);
        walk_sim(m,o,c::tail(q),c::tail(g),i+1,unused);
        let r=raw_walk(m,c::tail(q),c::tail(g),i+1,unused);
        let a=c::walk(o,c::tail(q),c::tail(g),(m.view)(unused));
        let start=c::State{empty:r.empty,negative:r.negative,physical: if selected::double_column(r.empty) {(m.double)(Site::Column(i),r.physical)} else {r.physical}};
        let col=c::column(o,a);
        row_sim(m,o,start,col,i,0,c::head(q));
        row_sim(m,o,row(m,start,i,0,c::head(q)),c::step(o,col,0,c::head(q)),i,1,c::head(g));
    }
}
pub proof fn returned_coordinates<R,T>(m:Coordinates<R,T>,o:c::Group<T>,q:Seq<int>,g:Seq<int>,unused:R)
    requires operations(m,o),c::legal(q),c::legal(g)
    ensures (m.ok)(returned_point(m,q,g,unused)),
            (m.view)(returned_point(m,q,g,unused))==c::finish(o,c::walk(o,q,g,(m.view)(unused)))
{
    walk_sim(m,o,q,g,0,unused);
    let r=raw_walk(m,q,g,0,unused);
    if r.empty {} else if r.negative {}
}
}
