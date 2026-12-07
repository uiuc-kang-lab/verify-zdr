use vstd::slice::slice_subrange;
use vstd::prelude::*;
verus! {
// 0..6 use the query driver's public traffic-channel order. 7..9 are setup.
pub open spec fn fits(port:u8,n:u64)->bool {
    match port { 1|4=>n==16, 2=>9<=n<=16401, 3=>26<=n<=61466,
                 5=>25<=n<=16417, 6=>10<=n<=61450, _=>true }
}
pub struct Guard { pub used:[u64;7], pub caps:[u64;7], pub stopped:bool }
impl Guard {
    pub open spec fn valid(&self)->bool {
        forall|i:int| 0<=i<7 ==> self.used@[i]<=self.caps@[i]
    }
    pub fn new(caps:[u64;7])->(g:Self)
        ensures g.caps==caps,g.used@==seq![0u64,0,0,0,0,0,0],!g.stopped,g.valid()
    { Self { used:[0;7],caps,stopped:false } }
    pub fn admit(&mut self,port:u8,n:u64)->(yes:bool)
        requires old(self).valid(),port<10
        ensures final(self).valid(),final(self).caps==old(self).caps,
            final(self).stopped==!yes,
            yes==(!old(self).stopped && fits(port,n) &&
                         (port>=7 || old(self).used@[port as int]<old(self).caps@[port as int])),
            forall|i:int| 0<=i<7 ==> final(self).used@[i] as nat==
                old(self).used@[i] as nat + if yes && port as int==i {1nat} else {0nat}
    {
        let sized=match port {1|4=>n==16,2=>n>=9 && n<=16401,3=>n>=26 && n<=61466,
                              5=>n>=25 && n<=16417,6=>n>=10 && n<=61450,_=>true};
        let j=port as usize;
        if self.stopped || !sized || (j<7 && self.used[j]>=self.caps[j]) {
            self.stopped=true;return false;
        }
        if j<7 {self.used[j]+=1;}
        true
    }
}
pub type Row=(u8,u64);
pub open spec fn count(s:Seq<Row>,lane:u8)->nat decreases s.len() {
    if s.len()==0 {0} else { (if s.first().0==lane {1nat} else {0nat}) + count(s.skip(1),lane) }
}
pub open spec fn kept(s:Seq<Row>)->Seq<Row> decreases s.len() {
    if s.len()==0 || !fits(s.first().0,s.first().1) {Seq::empty()}
    else {seq![s.first()]+kept(s.skip(1))}
}
pub open spec fn cut(s:Seq<Row>)->bool decreases s.len() {
    s.len()>0 && (!fits(s.first().0,s.first().1) || cut(s.skip(1)))
}
pub proof fn prepend(r:Row,s:Seq<Row>,i:u8)
   ensures count(seq![r]+s,i)==(if r.0==i {1nat} else {0nat})+count(s,i) {
    assert((seq![r]+s).first()==r);
    assert((seq![r]+s).skip(1)=~=s);
}
pub open spec fn within(g:&Guard,s:Seq<Row>)->bool {
    forall|i:u8| i<7 ==> g.used@[i as int] as nat+#[trigger] count(s,i)<=g.caps@[i as int]
}
// Induct over the already reached public inputs of any one original run. A
// concrete caller applies admit immediately before its otherwise eligible call.
pub fn replay(g:&mut Guard,rows:&[(u8,u64)])->(k:usize)
    requires old(g).valid(),!old(g).stopped,within(old(g),kept(rows@)),
             forall|i:int| 0<=i<rows.len() ==> rows@[i].0<10,
    ensures k==kept(rows@).len(),final(g).stopped==cut(rows@),final(g).valid(),
        final(g).caps==old(g).caps,
        forall|i:u8| i<7 ==> final(g).used@[i as int] as nat==
            old(g).used@[i as int] as nat+#[trigger] count(kept(rows@),i),
    decreases rows.len() {
    if rows.len()==0 {return 0;}
    let r=rows[0];let ghost tail=rows@.skip(1);
    proof { if fits(r.0,r.1) {
        assert forall|i:u8| i<7 implies count(kept(rows@),i)==
                (if i==r.0 {1nat} else {0nat})+count(kept(tail),i) by {prepend(r,kept(tail),i);}
        if r.0<7 {assert(old(g).used@[r.0 as int] as nat+count(kept(rows@),r.0)<=old(g).caps@[r.0 as int]);}
    }
    }
    let yes=g.admit(r.0,r.1);
    if !yes {return 0;}
    assert forall|i:u8| i<7 implies g.used@[i as int] as nat+#[trigger] count(kept(tail),i)<=g.caps@[i as int] by {
        prepend(r,kept(tail),i);
        assert(old(g).used@[i as int] as nat+count(kept(rows@),i)<=old(g).caps@[i as int]);
        assert(g.used@[i as int] as nat==old(g).used@[i as int] as nat+if r.0==i {1nat} else {0nat});
    }
    let rest=slice_subrange(rows,1,rows.len());assert(rest@=~=tail);
    let k=replay(g,rest);
    assert(kept(tail).len()<=tail.len()) by { length(tail); }
    k+1
}
pub proof fn length(s:Seq<Row>) ensures kept(s).len()<=s.len() decreases s.len() {
    if s.len()>0 {length(s.skip(1));}
}
}
