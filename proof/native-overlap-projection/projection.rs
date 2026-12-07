use vstd::prelude::*;
use crate::first::flight_history::query_driver::{Call, Input};
use crate::pending;
use crate::monitor::{Monitor, ObserverState, Public, UNSEEN};

verus! {

// One consistent selection is used for a call's submission and its return.
// Selections may depend on the entire addressed call and differ by backend.
pub enum Cut { Settled(Seq<pending::Return>), Running(pending::Open,nat) }
pub struct Backend {pub cut:Cut,pub select:spec_fn(Call)->bool}
pub open spec fn valid(b:Backend)->bool {
    match b.cut {Cut::Settled(_)=>true, Cut::Running(x,k)=>x.qualified() && k<=2*x.done.len()+1}
}
pub open spec fn included(xs:Seq<Call>,p:spec_fn(Call)->bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {included(xs.drop_last(),p)+if p(xs.last()) {1nat} else {0nat}}
}
pub open spec fn counts(b:Backend)->(nat,nat) {
    match b.cut {
        Cut::Settled(rows)=>{
            let c=included(pending::calls(rows),b.select); (c,c)
        },
        Cut::Running(x,k)=>(included(pending::prefix_issued(x,k),b.select),
                            included(pending::calls(pending::prefix_returned(x,k)),b.select)),
    }
}
pub proof fn synchronous(b:Backend)
    requires valid(b),
    ensures counts(b).1<=counts(b).0<=counts(b).1+1,
{
    if let Cut::Running(x,k)=b.cut {
        pending::prefix(x,k,Input::InitiatorFirst);
        let done=pending::calls(pending::prefix_returned(x,k));
        let issued=pending::prefix_issued(x,k);
        if k%2!=0 {
            assert(issued =~= done.push(issued.last()));
            assert(issued.drop_last() =~= done);
        }
    }
}
pub open spec fn total(xs:Seq<Backend>,issued:bool)->nat decreases xs.len() {
    if xs.len()==0 {0} else {
        let c=counts(xs.last());total(xs.drop_last(),issued)+if issued{c.0}else{c.1}
    }
}
pub proof fn capacity(xs:Seq<Backend>)
    requires forall|j:int| 0<=j<xs.len() ==> valid(#[trigger] xs[j]),
    ensures total(xs,false)<=total(xs,true)<=total(xs,false)+xs.len(),
    decreases xs.len(),
{
    if xs.len()>0 {synchronous(xs.last());capacity(xs.drop_last());}
}

// Count both Snow methods, encrypt only, or decrypt only in the actual decoder.
pub open spec fn issue(m:u8,which:u8)->bool {
    (m==2 && which!=2) || (m==7 && which!=1)
}
pub open spec fn returned(m:u8,which:u8)->bool {
    (m==3 && which!=2) || (m==8 && which!=1)
}
pub open spec fn tally(v:ObserverState,word:Seq<Public>,which:u8)->Option<(ObserverState,nat,nat)>
    decreases word.len(),
{
    if word.len()==0 {Some((v,0,0))} else {
        match tally(v,word.drop_last(),which) {
            None=>None,Some((before,started,done))=>match crate::monitor::response(before,word.last()) {
                None=>None,Some((after,m))=>Some((after,started+if issue(m,which){1nat}else{0nat},
                                                   done+if returned(m,which){1nat}else{0nat})),
            }
        }
    }
}
pub open spec fn initial()->ObserverState {
    ObserverState{current:None,slots:seq![UNSEEN,UNSEEN]}
}
pub fn check_cut(word:&Vec<Public>,k:usize,which:u8)->(ok:bool)
    ensures ok ==> k<=word.len() && which<=2 &&
        (tally(initial(),word@.take(k as int),which) matches Some((_,a,b)) && a==b+2),
{
    if k>word.len() || which>2 {return false;}
    let mut slots=Vec::new(); slots.push(UNSEEN); slots.push(UNSEEN);
    let mut monitor=Monitor{current:None,slots};
    let mut i=0usize;
    let mut started=0usize;
    let mut done=0usize;
    assert(word@.take(0) =~= Seq::<Public>::empty());
    assert(monitor.slots@ =~= seq![UNSEEN,UNSEEN]);
    assert(monitor.view()==initial());
    while i<k
        invariant i<=k<=word.len(),started<=i,done<=i,
            tally(initial(),word@.take(i as int),which)==Some((monitor.view(),started as nat,done as nat)),
        decreases k-i,
    {
        let msg=word[i];
        let Some(m)=monitor.feed(msg) else {return false;};
        if (m==2 && which!=2) || (m==7 && which!=1) {started+=1;}
        if (m==3 && which!=2) || (m==8 && which!=1) {done+=1;}
        assert(word@.take(i+1).drop_last() =~= word@.take(i as int));
        assert(word@.take(i+1).last()==msg);
        i+=1;
    }
    started>=done && started-done==2
}

// Missing native charges or extra backend returns explicitly price a proposed
// count match. At exact correspondence both error allowances are zero.
pub proof fn two_required(word:Seq<Public>,which:u8,backends:Seq<Backend>,missing:nat,extra:nat)
    requires forall|j:int| 0<=j<backends.len() ==> valid(#[trigger] backends[j]),
        tally(initial(),word,which) matches Some((_,a,b)) && a==b+2 &&
            a<=total(backends,true)+missing && total(backends,false)<=b+extra,
    ensures 2<=backends.len()+missing+extra,
{
    capacity(backends);
}
}
