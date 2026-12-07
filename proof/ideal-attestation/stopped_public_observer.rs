// Stop only on a prefix observed so far. The input ending alone does not publish a terminal marker.
pub mod stopped_public_observer {
use super::*;
verus! {
pub struct Item<E> { pub token:E, pub terminal:bool }
pub struct Cut<E> { pub seen:Seq<Item<E>>, pub by_rule:bool, pub terminal:bool }
impl<E> Cut<E> { pub open spec fn done(self)->bool {self.by_rule || self.terminal} }
pub type Rule<K,E>=spec_fn(K,Seq<Item<E>>)->bool;
pub open spec fn step<K,E>(s:K,r:Rule<K,E>,c:Cut<E>,x:Item<E>)->Cut<E> {
    if c.done(){c}else{let h=c.seen.push(x);Cut{seen:h,by_rule:r(s,h),terminal:x.terminal}}
}
pub open spec fn cut<K,E>(s:K,r:Rule<K,E>,xs:Seq<Item<E>>)->Cut<E> decreases xs.len() {
    if xs.len()==0 {Cut{seen:Seq::empty(),by_rule:r(s,Seq::empty()),terminal:false}}
    else {step(s,r,cut(s,r,xs.drop_last()),xs.last())}
}
pub proof fn shape<K,E>(s:K,r:Rule<K,E>,xs:Seq<Item<E>>)
    ensures ({let c=cut(s,r,xs);let n=c.seen.len();
        &&& n<=xs.len() && c.seen==xs.take(n as int)
        &&& c.by_rule==r(s,c.seen) && c.terminal==(n>0 && c.seen.last().terminal)
        &&& (n<xs.len() ==> c.done())
        &&& cut(s,r,c.seen)==c}),
    decreases xs.len(),
{
    if xs.len()>0 {let p=xs.drop_last();let c=cut(s,r,p);shape(s,r,p);
        assert(p.push(xs.last()) =~= xs);
        if c.done() {assert(xs.take(c.seen.len() as int) =~= p.take(c.seen.len() as int));}
        else{assert(c.seen =~= p);}
    }else {assert(xs =~= Seq::empty());}
}
pub proof fn prefix<K,E>(s:K,r:Rule<K,E>,xs:Seq<Item<E>>,k:int)
    requires 0<=k<=xs.len(),
    ensures ({let short=cut(s,r,xs.take(k));let full=cut(s,r,xs);
        &&& short.done() ==> full==short
        &&& !short.done() ==> short.seen==xs.take(k) && k<=full.seen.len()
        &&& short.seen==full.seen.take(if k<full.seen.len(){k}else{full.seen.len() as int})}),
    decreases xs.len(),
{
    let short=cut(s,r,xs.take(k));let full=cut(s,r,xs);
    shape(s,r,xs);shape(s,r,xs.take(k));
    if k==xs.len(){assert(xs.take(k) =~= xs);}
    else{let p=xs.drop_last();let c=cut(s,r,p);shape(s,r,p);assert(p.take(k) =~= xs.take(k));prefix(s,r,p,k);
        if !c.done(){assert(c.seen =~= p);}
    }
    if short.done(){assert(full.seen.take(full.seen.len() as int) =~= full.seen);}
    else{assert(full.seen.take(k) =~= xs.take(k));}
}
pub proof fn first<K,E>(s:K,r:Rule<K,E>,xs:Seq<Item<E>>,i:int)
    requires 0<=i<cut(s,r,xs).seen.len(),
    ensures !r(s,xs.take(i)),i>0 ==> !xs[i-1].terminal,
{
    shape(s,r,xs);prefix(s,r,xs,i);let p=xs.take(i);shape(s,r,p);let c=cut(s,r,p);
    if c.done(){assert(c==cut(s,r,xs));assert(c.seen.len()<=i);}
    assert(c.seen==p && !c.by_rule && !c.terminal);
    if i>0{assert(p.last()==xs[i-1]);}
}
pub proof fn no_end<K,E>(s:K,r:Rule<K,E>,xs:Seq<Item<E>>)
    requires forall|i:int|0<=i<xs.len() ==> !(#[trigger]xs[i]).terminal,
    ensures !cut(s,r,xs).terminal,
{
    shape(s,r,xs);let v=cut(s,r,xs);
    if v.seen.len()>0{assert(v.seen.last()==xs[v.seen.len()-1]);}
}
// A host that changes the continuation may use a passive-projection result only when its own
// next public observation (including its presence) agrees up to the cut on this coupled ticket.
pub open spec fn follows<K,E>(s:K,r:Rule<K,E>,base:Seq<Item<E>>,active:Seq<Item<E>>)->bool {
    forall|i:int|0<=i<=base.len() && !(#[trigger]cut(s,r,base.take(i))).done() ==>
        ((i<base.len())==(i<active.len()) && (i<base.len() ==> base[i]==active[i]))
}
pub proof fn realized<K,E>(s:K,r:Rule<K,E>,base:Seq<Item<E>>,active:Seq<Item<E>>)
    requires follows(s,r,base,active),ensures cut(s,r,base)==cut(s,r,active),
{
    let c=cut(s,r,base);let n=c.seen.len() as int;shape(s,r,base);
    assert forall|i:int|0<=i<n implies i<active.len() && base[i]==#[trigger] active[i] by {
        prefix(s,r,base,i);shape(s,r,base.take(i));
        if cut(s,r,base.take(i)).done(){assert(n<=i);}
    }
    if n>0{let j=n-1;prefix(s,r,base,j);shape(s,r,base.take(j));
        if cut(s,r,base.take(j)).done(){assert(n<=j);}
        assert(!cut(s,r,base.take(j)).done());
        assert(j<active.len() && base[j]==active[j]);}
    assert(active.take(n) =~= c.seen);prefix(s,r,active,n);
    if !c.done(){assert(n==base.len());assert(base.take(n) =~= base);assert(active =~= base);}
}

pub trait PublicRule<K,E> {
    spec fn test(&self,seed:K,seen:Seq<Item<E>>)->bool;
    fn decide(&self,seed:&K,seen:&[Item<E>])->(v:bool) ensures v==self.test(*seed,seen@);
}
pub struct Watch<K,E,R:PublicRule<K,E>> {seed:K,rule:R,seen:Vec<Item<E>>,by_rule:bool,terminal:bool}
impl<K,E,R:PublicRule<K,E>> Watch<K,E,R>{
    pub closed spec fn key(&self)->K{self.seed}
    pub closed spec fn policy(&self)->Rule<K,E>{|s:K,h:Seq<Item<E>>|self.rule.test(s,h)}
    pub closed spec fn view(&self)->Cut<E>{Cut{seen:self.seen@,by_rule:self.by_rule,terminal:self.terminal}}
    pub fn new(seed:K,rule:R)->(w:Self)
        ensures w.key()==seed,w.policy()==(|s:K,h:Seq<Item<E>>|rule.test(s,h)),w.view()==cut(seed,w.policy(),Seq::empty()),
    {
        let seen=Vec::new();let by_rule=rule.decide(&seed,seen.as_slice());
        Watch{seed,rule,seen,by_rule,terminal:false}
    }
    pub fn observe(&mut self,x:Item<E>)
        ensures final(self).key()==old(self).key(),final(self).policy()==old(self).policy(),
            final(self).view()==step(old(self).key(),old(self).policy(),old(self).view(),x),
    {
        if !self.by_rule && !self.terminal{
            self.terminal=x.terminal;self.seen.push(x);self.by_rule=self.rule.decide(&self.seed,self.seen.as_slice());
        }
    }
    pub fn results(&self)->(o:(&[Item<E>],bool,bool))
        ensures o.0@==self.view().seen,o.1==self.view().by_rule,o.2==self.view().terminal,
    {(self.seen.as_slice(),self.by_rule,self.terminal)}
}
// Each token is one completed observation at the chosen interface. Bytes may contain any fragment.
pub struct Transfer {pub kind:u8,pub phase:u8,pub source:u8,pub destination:u8,pub bytes:Vec<u8>}
pub struct Selection {pub kind:u8,pub phase:u8,pub destination:u8,pub occurrence:usize,pub first:Option<u8>}
pub struct Matches;
pub open spec fn hit(seed:Selection,t:Transfer)->bool{
    t.kind==seed.kind && t.phase==seed.phase && t.destination==seed.destination
    && match seed.first {None=>true,Some(b)=>t.bytes.len()>0 && t.bytes@[0]==b}
}
pub open spec fn count(seed:Selection,h:Seq<Item<Transfer>>)->nat decreases h.len(){
    if h.len()==0{0}else{count(seed,h.drop_last())+if hit(seed,h.last().token){1nat}else{0nat}}
}
impl PublicRule<Selection,Transfer> for Matches {
    open spec fn test(&self,s:Selection,h:Seq<Item<Transfer>>)->bool{count(s,h)>=s.occurrence}
    fn decide(&self,s:&Selection,h:&[Item<Transfer>])->(v:bool){
        let mut n:usize=0;
        for i in 0..h.len()
            invariant n<=i,count(*s,h@.take(i as int))==n,
        {
            let t=&h[i].token;
            let starts=match s.first{None=>true,Some(b)=>t.bytes.len()>0 && t.bytes[0]==b};
            if t.kind==s.kind && t.phase==s.phase && t.destination==s.destination && starts{n+=1;}
            proof{let next=h@.take(i+1);assert(next.drop_last() =~= h@.take(i as int));assert(next.last()==h@[i as int]);}
        }
        assert(h@.take(h.len() as int) =~= h@);n>=s.occurrence
    }
}
}
}
