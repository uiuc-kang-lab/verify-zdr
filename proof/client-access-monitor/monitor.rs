use vstd::prelude::*;
use crate::graph::{self, Cursor, Edge, Step};

verus! {

pub const START: u64 = 0x383ef8;
pub const UNSEEN: u8 = 13;

// These are the destination PCs of the selected native transfers. The failure
// block also has an incoming edge reached before the opening call.
pub open spec fn marker(pc:u64, phase:u8) -> u8 {
    match pc {
        0x5138c8 => 1, 0x5149b8 => 2, 0x51393c => 3, 0x513954 => 4, 0x3840b4 => 5,
        0x5137d0 => 6, 0x514534 => 7, 0x513848 => 8, 0x513858 => 9, 0x3857a0 => 10,
        0x3857a4 => 11, 0x385858 => if phase == 10 {12} else {0}, _ => 0,
    }
}
pub fn decode(pc:u64, phase:u8) -> (m:u8) ensures m==marker(pc,phase) {
    match pc {
        0x5138c8 => 1, 0x5149b8 => 2, 0x51393c => 3, 0x513954 => 4, 0x3840b4 => 5,
        0x5137d0 => 6, 0x514534 => 7, 0x513848 => 8, 0x513858 => 9, 0x3857a0 => 10,
        0x3857a4 => 11, 0x385858 => if phase == 10 {12} else {0}, _ => 0,
    }
}

#[derive(Copy, Clone)]
pub enum Public { Schedule(Option<usize>), Access(u64) }
pub struct ObserverState { pub current:Option<usize>, pub slots:Seq<u8> }

pub open spec fn response(v:ObserverState, observation:Public) -> Option<(ObserverState,u8)> {
    match observation {
        Public::Schedule(to) => {
            if to matches Some(i) && i>=v.slots.len() { None }
            else { Some((ObserverState {current:to,slots:v.slots},0)) }
        },
        Public::Access(pc) => match v.current {
            None => Some((v,0)),
            Some(i) => {
                if i>=v.slots.len() {None} else {
                    let p=v.slots[i as int];
                    if pc==START {
                        if p==UNSEEN {Some((ObserverState{current:v.current,slots:v.slots.update(i as int,0)},0))} else {None}
                    } else if p==UNSEEN { Some((v,0)) } else {
                        let m=marker(pc,p);
                        if m==0 {Some((v,0))} else if graph::legal(p as int,m as int) {
                            Some((ObserverState{current:v.current,slots:v.slots.update(i as int,m)},m))
                        } else {None}
                    }
                }
            },
        },
    }
}

pub struct Monitor { pub current:Option<usize>, pub slots:Vec<u8> }
impl Monitor {
    pub open spec fn view(&self)->ObserverState {ObserverState{current:self.current,slots:self.slots@}}
    pub fn feed(&mut self, observation:Public) -> (out:Option<u8>)
        ensures match response(old(self).view(),observation) {
            None=>out.is_none() && final(self).view()==old(self).view(),
            Some((v,m))=>out==Some(m) && final(self).view()==v,
        },
    {
        match observation {
            Public::Schedule(to)=>{
                if let Some(i)=to { if i>=self.slots.len(){return None;} }
                self.current=to;
            },
            Public::Access(pc)=>if let Some(i)=self.current {
                if i>=self.slots.len(){return None;}
                let p=self.slots[i];
                if pc==START {
                    if p!=UNSEEN {return None;}
                    self.slots.set(i,0);
                } else if p!=UNSEEN {
                    let m=decode(pc,p);
                    if m!=0 {
                        if p>=13 || (if m==12 {p!=10} else {p+1!=m}) {return None;}
                        self.slots.set(i,m);
                        return Some(m);
                    }
                }
            },
        }
        Some(0)
    }
}

pub open spec fn observable(table:Seq<[bool;13]>, pcs:Seq<u64>, e:Edge) -> bool {
    &&& e.src<table.len() && e.dst<pcs.len() && pcs[e.dst as int]!=START
    &&& forall|p:int| 0<=p<13 && #[trigger] table[e.src as int][p] ==>
            marker(pcs[e.dst as int],p as u8) as int==e.mark
}
pub fn inspect(table:&Vec<[bool;13]>,pcs:&Vec<u64>,edges:&Vec<Edge>,start:usize) -> (ok:bool)
    ensures ok ==> graph::closed(table@,edges@,start) && pcs.len()==table.len() && start<pcs.len()
         && pcs@[start as int]==START && forall|j:int| 0<=j<edges.len() ==> observable(table@,pcs@,#[trigger] edges@[j]),
{
    if !graph::certify(table,edges,start) || pcs.len()!=table.len() || start>=pcs.len() || pcs[start]!=START {return false;}
    let mut j=0usize;
    while j<edges.len()
        invariant j<=edges.len(), forall|k:int| 0<=k<j ==> observable(table@,pcs@,#[trigger] edges@[k]),
        decreases edges.len()-j,
    {
        let e=&edges[j];
        if e.src>=table.len() || e.dst>=pcs.len() || pcs[e.dst]==START {return false;}
        let mut p=0usize;
        while p<13
            invariant p<=13, e.src<table.len(),e.dst<pcs.len(),pcs@[e.dst as int]!=START,
                forall|k:int| 0<=k<p && #[trigger] table@[e.src as int][k] ==> marker(pcs@[e.dst as int],k as u8) as int==e.mark,
            decreases 13-p,
        {
            if table[e.src][p] && decode(pcs[e.dst],p as u8) as usize!=e.mark { return false; }
            p+=1;
        }
        j+=1;
    }
    true
}

// Thread slots are public stable identities for the interval. Enroll is the
// arrival at the first-request entry. Preamble covers all prior nonentry PCs.
pub enum Action { Schedule(Option<usize>), Enroll, Preamble(u64), Transfer(nat) }
pub struct Native { pub current:Option<usize>, pub seen:Seq<bool>, pub cursors:Seq<Cursor> }
pub open spec fn denotes(v:ObserverState,n:Native)->bool {
    &&& v.current==n.current && v.slots.len()==n.cursors.len() && n.seen.len()==v.slots.len()
    &&& forall|i:int| 0<=i<v.slots.len() ==> #[trigger] v.slots[i]==
        (if n.seen[i] {n.cursors[i].phase as u8} else {UNSEEN})
}
pub open spec fn transition(n:Native,a:Action,es:Seq<Edge>,pcs:Seq<u64>,start:usize)
        -> Option<(Native,Public,Option<Step>)> {
    match a {
        Action::Schedule(to) => if to matches Some(i) && i>=n.seen.len() {None} else {
            Some((Native{current:to,..n},Public::Schedule(to),None))},
        Action::Preamble(pc) => if n.current.is_none() ||
            (n.current matches Some(i) && i<n.seen.len() && !n.seen[i as int] && pc!=START)
            {Some((n,Public::Access(pc),None))} else {None},
        Action::Enroll => if n.current matches Some(i) && i<n.seen.len() && !n.seen[i as int]
            && n.cursors[i as int].pc==start && n.cursors[i as int].phase==0 {
            let i=n.current.unwrap();
            Some((Native{seen:n.seen.update(i as int,true),..n},Public::Access(START),None))
        } else {None},
        Action::Transfer(j) => if n.current matches Some(i) && i<n.seen.len() && n.seen[i as int] &&
             j<es.len() && n.cursors[i as int].pc==es[j as int].src {
            let e=es[j as int];
            let i=n.current.unwrap();
            Some((Native{cursors:graph::advance(n.cursors,i as nat,e),..n},Public::Access(pcs[e.dst as int]),
                  Some(Step{owner:i as nat,edge:j})))
        } else {None},
    }
}

pub open spec fn ready(ts:Seq<[bool;13]>,es:Seq<Edge>,pcs:Seq<u64>,start:usize)->bool {
    graph::closed(ts,es,start) && pcs.len()==ts.len() && start<pcs.len() && pcs[start as int]==START &&
    forall|j:int| 0<=j<es.len() ==> observable(ts,pcs,#[trigger] es[j])
}

pub proof fn exact_step(ts:Seq<[bool;13]>,es:Seq<Edge>,pcs:Seq<u64>,start:usize,n:Native,v:ObserverState,a:Action)
    requires ready(ts,es,pcs,start),graph::represented(ts,n.cursors),denotes(v,n),
    ensures transition(n,a,es,pcs,start) matches Some((after,msg,step)) ==>
        (response(v,msg) matches Some((w,m)) && denotes(w,after) && graph::represented(ts,after.cursors)
          && m as int == (match step {Some(s)=> es[s.edge as int].mark as int,None=>0})),
{
    match a {
        Action::Transfer(j) => {
            if let Some((after,msg,step))=transition(n,a,es,pcs,start) {
                let i=n.current.unwrap() as int;
                let e=es[j as int];
                let p=n.cursors[i].phase;
                assert(graph::row_ok(ts,e) && observable(ts,pcs,e));
                assert(0<=p<13 && ts[e.src as int][p]);
                assert(v.slots[i]==p as u8);
                let m=marker(pcs[e.dst as int],p as u8);
                assert(m as int==e.mark && graph::legal(p,m as int));
                let w=response(v,msg).unwrap().0;
                assert forall|k:int| 0<=k<w.slots.len() implies #[trigger] w.slots[k]==
                    (if after.seen[k] {after.cursors[k].phase as u8} else {UNSEEN}) by {
                    if k!=i {assert(w.slots[k]==v.slots[k]);assert(after.cursors[k]==n.cursors[k]);}
                }
                assert forall|k:int| 0<=k<after.cursors.len() implies {
                    let c=#[trigger] after.cursors[k]; c.pc<ts.len() && 0<=c.phase<13 && ts[c.pc as int][c.phase]
                } by { if k!=i {assert(after.cursors[k]==n.cursors[k]);} }
            }
        },
        _=>{},
    }
}

pub open spec fn keep(msg:Public)->bool {
    match msg {
        Public::Schedule(_)=>true,
        Public::Access(pc)=>pc==START || marker(pc,0)!=0 || marker(pc,10)!=0,
    }
}
pub proof fn invisible(v:ObserverState,msg:Public)
    requires !keep(msg), v.current matches Some(i) ==> i<v.slots.len(),
    ensures response(v,msg)==Some((v,0u8)),
{}

pub struct Projection {pub end:Native,pub word:Seq<Public>,pub steps:Seq<Step>}
pub open spec fn project(n:Native,actions:Seq<Action>,es:Seq<Edge>,pcs:Seq<u64>,start:usize)
        -> Option<Projection> decreases actions.len() {
    if actions.len()==0 {Some(Projection{end:n,word:Seq::empty(),steps:Seq::empty()})}
    else {
        match transition(n,actions.first(),es,pcs,start) {
            None=>None,
            Some((middle,msg,step))=>match project(middle,actions.drop_first(),es,pcs,start) {
                None=>None, Some(p)=>Some(Projection{end:p.end,
                    word:if keep(msg) {seq![msg]+p.word} else {p.word},
                    steps:match step { Some(s)=>seq![s]+p.steps,None=>p.steps }})
            },
        }
    }
}
pub open spec fn hear(v:ObserverState,word:Seq<Public>,mark:u8)->Option<(ObserverState,nat)>
    decreases word.len()
{
    if word.len()==0 {Some((v,0))}
    else {
        match response(v,word.first()) {
            None=>None,Some((next,m))=>match hear(next,word.drop_first(),mark) {
                None=>None,Some((w,k))=>Some((w,k+if m==mark {1nat} else {0nat}))
            }
        }
    }
}

// Every schedule and every finite stopping point, including a suspended helper.
pub proof fn exact_prefix(ts:Seq<[bool;13]>,es:Seq<Edge>,pcs:Seq<u64>,start:usize,n:Native,
                          v:ObserverState,actions:Seq<Action>,mark:u8)
    requires ready(ts,es,pcs,start),graph::represented(ts,n.cursors),denotes(v,n),
        n.current matches Some(i) ==> i<n.seen.len(),1<=mark<=12,
    ensures project(n,actions,es,pcs,start) matches Some(p) ==> (
        graph::walk(es,n.cursors,p.steps)==Some(p.end.cursors)
        && (hear(v,p.word,mark) matches Some((w,k)) && denotes(w,p.end) && k==graph::issues(es,p.steps,mark as int))),
    decreases actions.len(),
{
    if actions.len()>0 {
        let a=actions.first();
        if let Some((middle,msg,step))=transition(n,a,es,pcs,start) {
            exact_step(ts,es,pcs,start,n,v,a);
            let (next,m)=response(v,msg).unwrap();
            if !keep(msg) {invisible(v,msg);}
            exact_prefix(ts,es,pcs,start,middle,next,actions.drop_first(),mark);
            if let Some(p)=project(middle,actions.drop_first(),es,pcs,start) {
                if keep(msg) {assert((seq![msg]+p.word).drop_first() =~= p.word);}
                match step {
                    Some(s)=>{
                        assert((seq![s]+p.steps).drop_first() =~= p.steps);
                        assert(graph::advance(n.cursors,s.owner,es[s.edge as int])==middle.cursors);
                    },
                    None=>assert(middle.cursors==n.cursors),
                }
            }
        }
    }
}

pub proof fn observed_balance(ts:Seq<[bool;13]>,es:Seq<Edge>,pcs:Seq<u64>,start:usize,owners:nat,
                              actions:Seq<Action>,issue:u8,returned:u8)
    requires ready(ts,es,pcs,start),1<=issue<returned<=10,
    ensures ({
        let n=Native{current:None,seen:Seq::new(owners,|_:int| false),cursors:graph::initial(owners,start)};
        let v=ObserverState{current:None,slots:Seq::new(owners,|_:int| UNSEEN)};
        project(n,actions,es,pcs,start) matches Some(p) ==> (
            hear(v,p.word,issue) matches Some((_,started)) && hear(v,p.word,returned) matches Some((_,done)) &&
            started==done+graph::pending(p.end.cursors,issue as int,returned as int) && started<=owners)
    }),
{
    let n=Native{current:None,seen:Seq::new(owners,|_:int| false),cursors:graph::initial(owners,start)};
    let v=ObserverState{current:None,slots:Seq::new(owners,|_:int| UNSEEN)};
    exact_prefix(ts,es,pcs,start,n,v,actions,issue);
    exact_prefix(ts,es,pcs,start,n,v,actions,returned);
    if let Some(p)=project(n,actions,es,pcs,start) {
        graph::prefix_balance(ts,es,start,owners,p.steps,issue as int,returned as int);
    }
}

// A scheduler cut can precede delivery of the final instruction observation.
// The exact result applies to the delivered prefix. One additional observation
// can add at most one occurrence of a chosen nonzero event.
pub proof fn one_undelivered(v:ObserverState,word:Seq<Public>,last:Public,mark:u8)
    requires mark>0,
    ensures hear(v,word.push(last),mark) matches Some((w,k)) ==> (
        hear(v,word,mark) matches Some((prev,j)) && j<=k<=j+1
        && (response(prev,last) matches Some((after,m)) && after==w && k==j+(if m==mark {1nat} else {0nat}))),
    decreases word.len(),
{
    reveal_with_fuel(hear,2);
    if word.len()==0 {
        assert(word.push(last).first()==last);
        assert(word.push(last).drop_first() =~= Seq::<Public>::empty());
    } else {
        assert(word.push(last).first()==word.first());
        assert(word.push(last).drop_first() =~= word.drop_first().push(last));
        if let Some((next,_))=response(v,word.first()) { one_undelivered(next,word.drop_first(),last,mark); }
    }
}
}
