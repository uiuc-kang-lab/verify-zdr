//! Exhaust both fair setup bits, execute the four source attempts and count their public votes.
use crate::fresh_batch::{self as batch,Entry,Input,Result};
use confined_boundary::{client::Primitives,prompt::Source};
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Setup { Enabled, Quiet, Denied, Unavailable }

pub fn select(high:bool,low:bool)->(out:Setup)
    ensures out==label(high,low),
{
    match (high,low) {
        (false,false)=>Setup::Enabled,(false,true)=>Setup::Quiet,
        (true,false)=>Setup::Denied,(true,true)=>Setup::Unavailable,
    }
}
pub open spec fn label(high:bool,low:bool)->Setup {
    if high{if low{Setup::Unavailable}else{Setup::Denied}}else if low{Setup::Quiet}else{Setup::Enabled}
}

pub open spec fn complete(rows:Seq<Entry<Setup,Result>>)->bool {
    &&& rows.len()==4
    &&& forall|i:int|0<=i<4 ==> ({
        let row=#[trigger] rows[i];
        &&& row.setup==label(i<2,i%2==0)
        &&& row.weight==1 && row.value.valid()
        &&& (row.value.class@ is Unavailable)==(row.setup==Setup::Unavailable)
    })
}

pub open spec fn public_count(rows:Seq<Entry<Setup,Result>>)->nat {
    (if rows[0].value.accept{1nat}else{0nat})+(if rows[1].value.accept{1nat}else{0nat})+
        (if rows[2].value.accept{1nat}else{0nat})+(if rows[3].value.accept{1nat}else{0nat})
}

pub fn execute<'p,'a,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,T:Source>(
    enabled:Input<'p,'a,C,G,R,X,F,T>,quiet:Input<'p,'a,C,G,R,X,F,T>,denied:Input<'p,'a,C,G,R,X,F,T>,
)->(out:(Vec<Entry<Setup,Result>>,u8))
    requires crate::budget::table_bound(),enabled.ready(),quiet.ready(),denied.ready(),
    ensures complete(out.0@),out.1==public_count(out.0@),
{
    let mut inputs=Vec::new();
    inputs.push(Entry{setup:select(false,false),weight:1,value:Some(enabled)});
    inputs.push(Entry{setup:select(false,true),weight:1,value:Some(quiet)});
    inputs.push(Entry{setup:select(true,false),weight:1,value:Some(denied)});
    inputs.push(Entry{setup:select(true,true),weight:1,value:None});
    let rows=batch::batch(inputs);
    assert forall|i:int|0<=i<4 implies ({
        let r=#[trigger] rows@[i];
        &&& r.setup==label(i<2,i%2==0) && r.weight==1 && r.value.valid()
        &&& (r.value.class@ is Unavailable)==(r.setup==Setup::Unavailable)
    }) by {if i==0 {} else if i==1 {} else if i==2 {} else {assert(i==3);}}
    let count=rows[0].value.accept as u8+rows[1].value.accept as u8+rows[2].value.accept as u8+rows[3].value.accept as u8;
    (rows,count)
}

}
