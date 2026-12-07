//! Finite two-run execution through the actual endpoint read, process and deliver bodies.
use vstd::prelude::*;
use confined_boundary::{composition::Handler,effects::{Hash,Io},noise_nk::Primitives};
use crate::{client,finite::Finite,issued,operations::zero};

verus! {
pub struct Buffers {
    pub input:Vec<u8>,pub scratch:Vec<u8>,pub request:Vec<u8>,pub response:Vec<u8>,pub tx:Vec<u8>,pub outgoing:Vec<u8>,
}

/// This projection includes the full values of public incoming bytes.
pub open spec fn public(s:&Finite)->(Seq<u8>,Seq<u8>) {(s.received(),s.observed())}
pub open spec fn paired(a:&Finite,b:&Finite,x:Seq<u8>,y:Seq<u8>)->bool {
    &&& a.remaining().len()==0 && b.remaining().len()==0
    &&& public(a)==(x,Seq::empty()) && public(b)==(y,Seq::empty())
    &&& a.received().len()==b.received().len()
    &&& (public(a)==public(b))==(x==y)
}

pub fn clients<P:Primitives,Q:Primitives,D:Hash>(
    first:client::PaddedAwaiting<P>,second:client::PaddedAwaiting<Q>,
    x:Vec<u8>,y:Vec<u8>,a:&mut Buffers,b:&mut Buffers)->(runs:(Finite,Finite))
    requires first.valid(),second.valid(),first.approval().max_response==second.approval().max_response,
        old(a).input.len()==first.approval().max_response+34,old(b).input.len()==old(a).input.len(),
        x.len()==y.len()<old(a).input.len(),
    ensures paired(&runs.0,&runs.1,x@,y@),
        runs.0.log()==seq![confined_boundary::effects::Call::Read(old(a).input.len() as nat,x@,false)] &&
            runs.1.log()==seq![confined_boundary::effects::Call::Read(old(b).input.len() as nat,y@,false)],
        zero(final(a).scratch@) && zero(final(a).response@) && zero(final(b).scratch@) && zero(final(b).response@),
{
    let mut l=Finite::new(x);let mut r=Finite::new(y);
    let one=first.finite_read_and_deliver::<D>(&mut l,&mut a.input,&mut a.scratch,&mut a.response);
    let two=second.finite_read_and_deliver::<D>(&mut r,&mut b.input,&mut b.scratch,&mut b.response);
    proof {assert(one is Stopped && two is Stopped);}
    proof {
        assert(l.received() =~= x@);assert(r.received() =~= y@);
        assert(l.observed() =~= Seq::empty());assert(r.observed() =~= Seq::empty());
        assert(l.log() =~= seq![confined_boundary::effects::Call::Read(old(a).input.len() as nat,x@,false)]);
        assert(r.log() =~= seq![confined_boundary::effects::Call::Read(old(b).input.len() as nat,y@,false)]);
    }
    (l,r)
}
pub open spec fn erased(b:&Buffers)->bool {
    zero(b.scratch@) && zero(b.request@) && zero(b.response@) && zero(b.tx@) && zero(b.outgoing@)
}
pub fn servers<P:Primitives,Q:Primitives,H:Handler,J:Handler,D:Hash>(
    first:issued::Ready<P>,second:issued::Ready<Q>,left:&mut H,right:&mut J,
    x:Vec<u8>,y:Vec<u8>,a:&mut Buffers,b:&mut Buffers)->(runs:(Finite,Finite))
    requires old(left).ready(),old(right).ready(),first.request_limit()==second.request_limit()<=61440,
        old(a).input.len()==first.request_limit()+33,old(b).input.len()==old(a).input.len(),
        x.len()==y.len()<old(a).input.len(),
    ensures paired(&runs.0,&runs.1,x@,y@),erased(final(a)) && erased(final(b)),
        runs.0.log()==seq![confined_boundary::effects::Call::Read(old(a).input.len() as nat,x@,false)] &&
            runs.1.log()==seq![confined_boundary::effects::Call::Read(old(b).input.len() as nat,y@,false)],
        final(left).calls()==old(left).calls() && final(right).calls()==old(right).calls(),
{
    let mut l=Finite::new(x);let mut r=Finite::new(y);
    let one=first.finite_serve::<H,D>(&mut l,left,&mut a.input,&mut a.scratch,&mut a.request,&mut a.response,&mut a.tx,&mut a.outgoing);
    let two=second.finite_serve::<J,D>(&mut r,right,&mut b.input,&mut b.scratch,&mut b.request,&mut b.response,&mut b.tx,&mut b.outgoing);
    proof {assert(one is ShortRead && two is ShortRead);}
    proof {
        assert(l.received() =~= x@);assert(r.received() =~= y@);
        assert(l.observed() =~= Seq::empty());assert(r.observed() =~= Seq::empty());
        assert(l.log() =~= seq![confined_boundary::effects::Call::Read(old(a).input.len() as nat,x@,false)]);
        assert(r.log() =~= seq![confined_boundary::effects::Call::Read(old(b).input.len() as nat,y@,false)]);
    }
    (l,r)
}

/// Rows supply coupled (left prefix, right prefix, multiplicity) after applying
/// either endpoint theorem. Tests can inspect every byte actually consumed.
pub type Row=(Seq<u8>,Seq<u8>,nat);
pub type Test=spec_fn((Seq<u8>,Seq<u8>))->bool;
pub open spec fn tally(rows:Seq<Row>,t:Test,left:bool)->nat decreases rows.len() {
    if rows.len()==0 {0} else {
        let (x,y,w)=rows.last();
        tally(rows.drop_last(),t,left)+(if t((if left{x}else{y},Seq::empty())){w}else{0nat})
    }
}
pub open spec fn different(rows:Seq<Row>)->nat decreases rows.len() {
    if rows.len()==0 {0} else {
        let (x,y,w)=rows.last();
        different(rows.drop_last())+(if x!=y{w}else{0nat})
    }
}
pub proof fn stopped_cost(rows:Seq<Row>,t:Test)
    ensures tally(rows,t,true)<=tally(rows,t,false)+different(rows),
        tally(rows,t,false)<=tally(rows,t,true)+different(rows),
    decreases rows.len(),
{if rows.len()>0 {stopped_cost(rows.drop_last(),t);}}
}
