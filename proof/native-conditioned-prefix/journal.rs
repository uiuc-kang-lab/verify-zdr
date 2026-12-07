pub mod relay_acquisition {
use super::*;
use native_receipt::{Node,Seen,child,atom};
use native_posterior::{Hop,chain,valid,issued};
use native_conditional::{history,active};
use application_prefix::{self as ap,Word};
use online_prefix::{Band,Rows,rows};
use online_law::layout;
use stopped_public_observer::{Item,Transfer,Rule,PublicRule,Watch,cut};
verus! {
proof fn append<K>(t:Rows,start:Node,legs:Seq<Hop>,a:Hop,h:Word<u32>,s:K,r:Rule<K,u32>)
    requires chain(t,start,a.before,legs),valid(t,a),active(s,r,h,legs),
        !cut(s,r,history(h,legs)).done(),
    ensures chain(t,start,a.after,legs.push(a)),history(h,legs.push(a))==history(h,legs).push(a.x),
        active(s,r,h,legs.push(a)),decreases legs.len(),
{
    reveal_with_fuel(chain,2);reveal_with_fuel(history,2);reveal_with_fuel(active,2);
    if legs.len()==0 {
        assert(legs.push(a)[0]==a);assert(legs.push(a).skip(1).len()==0);
        let next=h.push(a.x);assert(next.drop_last() =~= h);assert(next.last()==a.x);
        assert(cut(s,r,h).seen==h);
    }else {
        let first=legs[0];let tail=legs.skip(1);
        assert(legs.push(a)[0]==first);assert(legs.push(a).skip(1) =~= tail.push(a));
        append(t,first.after,tail,a,h.push(first.x),s,r);
    }
}
proof fn terminal_history<K>(s:K,r:Rule<K,u32>,h:Word<u32>,legs:Seq<Hop>)
    requires active(s,r,h,legs),ensures cut(s,r,history(h,legs)).seen==history(h,legs),decreases legs.len(),
{if legs.len()>0 {terminal_history(s,r,h.push(legs[0].x),legs.skip(1));}}
pub struct Record<K,R:PublicRule<K,u32>> {
    pub root:Node,pub node:Node,pub watch:Watch<K,u32,R>,pub legs:Ghost<Seq<Hop>>,
}
impl<K,R:PublicRule<K,u32>> Record<K,R> {
    pub open spec fn good(&self,t:Rows,l:Law<Word<u32>>,d:nat)->bool{
        let h=history(Seq::empty(),self.legs@);let s=self.watch.key();let r=self.watch.policy();
        &&& chain(t,self.root,self.node,self.legs@) && active(s,r,Seq::empty(),self.legs@)
        &&& self.watch.view()==cut(s,r,h) && self.node.mass>0 && self.node.mass==ap::whole(l,h)
        &&& layout(t,l,self.node.id as nat,self.node.mass as nat,h,s,r,d)
    }
    pub fn new(total:u32,seed:K,rule:R)->(a:Self)
        ensures a.root==(Node{id:0,mass:total}),a.node==a.root,a.legs@.len()==0,
            a.watch.key()==seed,a.watch.policy()==(|s:K,h:Word<u32>|rule.test(s,h)),
            a.watch.view()==cut(seed,a.watch.policy(),Seq::empty()),
    {
        let root=Node{id:0,mass:total};Record{root,node:root,watch:Watch::new(seed,rule),legs:Ghost(Seq::empty())}
    }
    pub proof fn begin(&self,t:Rows,l:Law<Word<u32>>,d:nat)
        requires self.node==self.root,self.legs@.len()==0,self.root.mass==weight(l),weight(l)>0,
            self.watch.view()==cut(self.watch.key(),self.watch.policy(),Seq::empty()),
            layout(t,l,self.node.id as nat,self.node.mass as nat,Seq::empty(),self.watch.key(),self.watch.policy(),d),
        ensures self.good(t,l,d),
    {ap::root_votes(l,ap::any());}
    pub proof fn handoff(&self,t:Rows,l:Law<Word<u32>>,future:Seq<bool>,f:ap::TestCut<u32>)
        requires self.good(t,l,future.len()),self.root.mass==weight(l),self.root.mass>0,
            layout(t,l,self.root.id as nat,self.root.mass as nat,Seq::empty(),self.watch.key(),self.watch.policy(),self.legs@.len()+future.len()),
            ap::branching::enough(l,Seq::empty(),self.legs@.len()+future.len()),
        ensures ({let s=self.watch.key();let r=self.watch.policy();let target=self.watch.view().seen;
            let n=self.node;let root=self.root;let votes=ap::left_vote(l,s,r,target,f);
            &&& n.mass==ap::whole(l,target) && n.mass>0
            &&& online_law::count(n.mass as nat,|k:nat|online_law::score(online_prefix::walk(t,n.id as nat,n.mass as nat,k,
                    future,s,r,self.watch.view()),f))==votes
            &&& online_law::count(root.mass as nat,|j:nat|{let p=online_prefix::walk(t,root.id as nat,root.mass as nat,j,
                    native_conditional::flips(self.legs@)+future,s,r,cut(s,r,Seq::empty()));
                    if target.is_prefix_of(p.cut.seen){online_law::score(p,f)}else{0nat}})==votes}),
    {
        let s=self.watch.key();let r=self.watch.policy();let legs=self.legs@;
        ap::root_votes(l,ap::any());native_conditional::conditional(t,l,self.root,self.node,legs,Seq::empty(),s,r,future,f);
        terminal_history(s,r,Seq::empty(),legs);
    }
    // The flip is a ghost parameter: the native capture and lookup never read it.
    pub fn record(&mut self,table:&[Vec<Band>],raw:&Transfer,Ghost(l):Ghost<Law<Word<u32>>>,Ghost(d):Ghost<nat>,
        Ghost(flip):Ghost<bool>)->(out:Seen)
        requires d>0,old(self).good(rows(table@),l,d),
        ensures final(self).root==old(self).root,final(self).watch.key()==old(self).watch.key(),
            final(self).watch.policy()==old(self).watch.policy(),
            match out {Seen::Accepted(slot)=>{
                let x=Item{token:atom(raw),terminal:false};
                let hop=Hop{before:old(self).node,after:final(self).node,x,slot:slot as int,flip};
                &&& final(self).legs@==old(self).legs@.push(hop)
                &&& final(self).good(rows(table@),l,(d-1) as nat)
                &&& final(self).watch.view().seen==old(self).watch.view().seen.push(x)
            },_=>final(self).node==old(self).node && final(self).legs==old(self).legs &&
                final(self).watch.view()==old(self).watch.view() && final(self).good(rows(table@),l,d)},
    {
        let ghost h=history(Seq::empty(),self.legs@);let ghost n=self.node;
        let out=native_receipt::admit(table,&mut self.node,&mut self.watch,raw);
        if let Seen::Accepted(slot)=out {
            let ghost x=Item{token:atom(raw),terminal:false};
            let ghost hop=Hop{before:n,after:self.node,x,slot:slot as int,flip};
            proof{
                let s=self.watch.key();let r=self.watch.policy();let t=rows(table@);
                assert(t[n.id as int]==table@[n.id as int]@);
                issued(t,l,hop,h,s,r,d);append(t,self.root,self.legs@,hop,Seq::empty(),s,r);
                let nx=h.push(x);assert(nx.drop_last() =~= h);assert(nx.last()==x);
            }
            self.legs=Ghost(self.legs@.push(hop));
        }
        out
    }
}
}
}
