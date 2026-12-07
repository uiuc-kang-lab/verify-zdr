pub mod ring_driver {
use super::*;
use crate::{bounded as ring,observer as ob,physical_schedule as phys,literal_observation as full};
use crate::cursor::Input;
use crate::bounded::{Lane,Outcome};
use crate::observer::{Route,Row,Notice,local,labels};
use crate::stopped_public_observer::{Cut,Rule,step};
use crate::literal_observation::Full;
use crate::application_prefix::Word;
verus! {

pub trait Gate {
    spec fn rule(&self)->Rule<(),Full>;
    spec fn state(&self)->Cut<Full>;
    fn done(&self)->(d:bool) ensures d==self.state().done();
    fn publish(&mut self,bytes:&[u8])
        requires !old(self).state().done(),
        ensures final(self).rule()==old(self).rule(),
            final(self).state()==step((),old(self).rule(),old(self).state(),fragment_driver::event(bytes@));
}
// A constant-space public consumer. Verus erases its proof-only history.
pub struct ByteGate { byte:u8, eof:bool, latched:bool, seen:Ghost<Word<Full>> }
impl ByteGate {
    pub fn new(byte:u8,eof:bool,stopped:bool)->(g:Self)
        ensures g.state().seen.len()==0, g.state().by_rule==stopped, !g.state().terminal,
    { Self{byte,eof,latched:stopped,seen:Ghost(Seq::empty())} }
}
impl Gate for ByteGate {
    closed spec fn rule(&self)->Rule<(),Full> {
        let byte=self.byte;let eof=self.eof;
        |_,h:Word<Full>| h.len()>0 && {let b=h.last().token.bytes;
            if b.len()==0{eof}else{b[0]==byte}}
    }
    closed spec fn state(&self)->Cut<Full> {Cut{seen:self.seen@,by_rule:self.latched,terminal:false}}
    fn done(&self)->(d:bool) {self.latched}
    fn publish(&mut self,b:&[u8]) {
        self.latched=if b.len()==0{self.eof}else{b[0]==self.byte};
        self.seen=Ghost(self.seen@.push(fragment_driver::event(b@)));
    }
}
// This adapter lets the original literal rule inspect its complete retained history.
// Its observer-owned transcript copies are separate from the dispatcher's copy loops.
pub struct Retained<R:literal_decoder::LiteralRule> {
    rule:R, seen:Vec<stopped_public_observer::Item<stopped_public_observer::Transfer>>, latched:bool, terminal:bool
}
impl<R:literal_decoder::LiteralRule> Retained<R>{
    pub fn resume(rule:R,prior:&[stopped_public_observer::Item<stopped_public_observer::Transfer>])->(g:Self)
        ensures g.rule()==(|_:(),h:Word<Full>|rule.test(h)),
            g.state()==stopped_public_observer::cut((),g.rule(),full::raw(prior@)),
    {
        let book=literal_decoder::Book{rows:Vec::new()};
        let adapter=literal_decoder::Adapter{book:&book,prior,rule:&rule};
        let nothing:&[stopped_public_observer::Item<u32>]=&[];
        assert(nothing@.len()==0);
        let d=adapter.rebuild(nothing);
        let ghost state=d.state().cut;
        let g=Self{rule,seen:d.seen,latched:d.by_rule,terminal:d.terminal};
        assert(g.rule() =~= (|_:(),h:Word<Full>|rule.test(h)));
        assert(g.state()==state);
        g
    }
    pub fn new(rule:R)->(g:Self)
        ensures g.rule()==(|_:(),h:Word<Full>|rule.test(h)),
            g.state()==stopped_public_observer::cut((),g.rule(),Seq::empty()),
    {
        let empty:&[stopped_public_observer::Item<stopped_public_observer::Transfer>]=&[];
        assert(full::raw(empty@) =~=Seq::empty());
        Self::resume(rule,empty)
    }
    pub fn items(&self)->(items:&[stopped_public_observer::Item<stopped_public_observer::Transfer>])
        ensures full::raw(items@)==self.state().seen,
    {self.seen.as_slice()}
}
impl<R:literal_decoder::LiteralRule> Gate for Retained<R> {
    closed spec fn rule(&self)->Rule<(),Full> { |_,h:Word<Full>| self.rule.test(h) }
    closed spec fn state(&self)->Cut<Full> {Cut{seen:full::raw(self.seen@),by_rule:self.latched,terminal:self.terminal}}
    fn done(&self)->(d:bool){self.latched || self.terminal}
    fn publish(&mut self,piece:&[u8]){
        let mut bytes=Vec::new();bytes.extend_from_slice(piece);assert(bytes@ =~=piece@);
        let token=stopped_public_observer::Transfer{kind:0,phase:1,source:0,destination:1,bytes};
        let ghost before=self.seen@;
        self.seen.push(stopped_public_observer::Item{token,terminal:false});
        proof{assert(full::raw(self.seen@) =~=full::raw(before).push(fragment_driver::event(piece@)));}
        self.latched=self.rule.decide(&self.seen);
        assert(self.rule() =~= old(self).rule());
    }
}
pub open spec fn word(h:Seq<Row>,r:Route)->Word<Full>{phys::word(h,r)}
pub open spec fn cut(h:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>)->Cut<Full>{
    full::literal((),r,prior,word(h,owner))
}
pub open spec fn laid(bank:Seq<Lane>,rs:Seq<Route>,cap:spec_fn(Route)->nat,h:Seq<Row>)->bool {
    &&& bank.len()==rs.len()
    &&& forall|j:int| 0<=j<rs.len() ==> {
        let t=#[trigger] rs[j]; let lane=bank[j]; let l=local(labels(h),t);
        &&& ring::position(t)==j && lane.owner()==t && lane.capacity()==cap(t)
        &&& lane.holds(l) && ring::backlog(l).len()<=cap(t)
    }
}
pub open spec fn registered(h:Seq<Row>,rs:Seq<Route>)->bool{
    forall|j:int|0<=j<h.len() ==> rs.contains(ob::route(ob::erase(#[trigger] h[j].event)))
}
pub struct Report {pub taken:usize,pub copies:u128}
pub open spec fn finished(z:Report,h:Seq<Row>,r:Route,rule:Rule<(),Full>,prior:Cut<Full>,view:Cut<Full>)->bool {
    let p=h.take(z.taken as int);
    &&& z.taken<=h.len() && (z.taken==h.len() || view.done())
    &&& view==cut(p,r,rule,prior) && view.seen==prior.seen+word(p,r)
    &&& z.copies==ring::model_steps(p)
}
pub proof fn append(h:Seq<Row>,row:Row,owner:Route)
    ensures labels(h.push(row))==labels(h).push(ob::erase(row.event)),
        word(h.push(row),owner)==match ob::selected(row.event,owner){
            None=>word(h,owner),Some(x)=>word(h,owner).push(x)
        },
{
    let v=ob::observed(h.push(row));
    assert(labels(h.push(row)) =~= labels(h).push(ob::erase(row.event)));
    assert(v.drop_last() =~= ob::observed(h));assert(v.last().token==row.event);
}
pub proof fn prefix_valid(h:Seq<Row>,n:int)
    requires ob::valid(h),0<=n<=h.len(),ensures ob::valid(h.take(n)),decreases h.len()-n,
{
    if n<h.len(){let p=h.drop_last();assert(p.take(n) =~= h.take(n));prefix_valid(p,n);}
    else{assert(h.take(n) =~= h);}
}
// A row beyond an already reached stop needs no storage or scratch reservation.
pub open spec fn ready(h:Seq<Row>,t:Route,rs:Seq<Route>,cap:spec_fn(Route)->nat,scratch:nat)->bool{
    &&& rs.contains(t) && 0<=ring::position(t)<rs.len() && rs[ring::position(t)]==t
    &&& ring::backlog(local(labels(h),t)).len()<=cap(t) && cap(t)<=scratch
}
pub open spec fn admitted(inputs:Seq<Input>,rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>,
    rs:Seq<Route>,cap:spec_fn(Route)->nat,scratch:nat)->bool {
    forall|i:int|0<=i<rows.len() && !cut(rows.take(i),owner,r,prior).done() ==> {
            let n=ob::erase(#[trigger] rows[i].event);
            &&& inputs[i].notice()==n
            &&& ready(rows.take(i+1),ob::route(n),rs,cap,scratch)
            &&& ring::model_steps(rows.take(i+1))<=u128::MAX
        }
}
pub fn advance<G:Gate>(bank:&mut [Lane],notice:&Input,scratch:&mut[u8],g:&mut G,owner:Route,
    Ghost(h):Ghost<Seq<Row>>,Ghost(row):Ghost<Row>,Ghost(rs):Ghost<Seq<Route>>,Ghost(cap):Ghost<spec_fn(Route)->nat>)
    ->(steps:usize)
    requires ob::valid(h.push(row)),notice.notice()==ob::erase(row.event),!old(g).state().done(),
        laid(old(bank)@,rs,cap,h),ready(h.push(row),ob::route(notice.notice()),rs,cap,old(scratch).len() as nat),
    ensures final(g).rule()==old(g).rule(),final(scratch).len()==old(scratch).len(),
        laid(final(bank)@,rs,cap,h.push(row)),steps==ring::bytes(notice.notice()),
        final(g).state()==match ob::selected(row.event,owner){
            None=>old(g).state(), Some(x)=>step((),old(g).rule(),old(g).state(),x)
        },
{
    let ghost next=h.push(row);let ghost oldbank=bank@;let ghost oldview=g.state();let ghost oldviewrule=g.rule();
    proof{append(h,row,owner);assert(next.drop_last() =~=h);assert(next.last()==row);}
        let t=ring::address(notice);
        let ghost j=ring::position(t);
        proof{assert(ready(next,t,rs,cap,scratch.len() as nat));assert(rs[j]==t);}
        let out_length=scratch.len();
    let (result,steps)=ring::dispatch(bank,notice,&mut scratch[..out_length],Ghost(h),Ghost(row));
    proof{
        if let Outcome::Returned(n)=result {
            assert(next.drop_last() =~=h);assert(next.last()==row);assert(ob::valid(h));
            ob::next(next);ob::backlog(h,t);
            assert(ob::route(ob::erase(row.event))==t);
            match row.event{
                ob::Event::Read(s,data)=>{
                    let l=local(labels(h),t);
                    assert(ob::recover(l,ob::erase(row.event))==Some(row.event));
                    assert(data.len()<=ring::backlog(l).len());assert(ring::backlog(l).len()<=cap(t));
                    assert(n==data.len());assert(n<=out_length);assert(scratch.len()==out_length);
                },_=>{}
            }
        }
    }
    let same=t.id==owner.id && t.to_service==owner.to_service;
    let eof=matches!(notice,Input::Eof(_));
    proof{match notice {Input::Read(_,_)=>{},Input::Commit(_,_)=>{},Input::Issue(_,_)=>{},Input::Eof(_)=>{},Input::Shut(_)=>{}}
        assert(eof==(row.event is Eof));}
    if same {
        match result {
            Outcome::Returned(n)=>g.publish(&scratch[..n]),
            Outcome::Accepted=>{if eof {let empty:&[u8]=&[];assert(empty@ =~= Seq::<u8>::empty());g.publish(empty);}},
            _=>{}
        }
    }
    proof {
        match row.event {
            ob::Event::Read(s,data)=>{
                if same{assert(g.state()==step((),oldviewrule,oldview,fragment_driver::event(data)));}
            },
            ob::Event::Eof(_)=>{if same{assert(g.state()==step((),oldviewrule,oldview,fragment_driver::event(Seq::empty())));}},
            _=>{}
        }
        assert forall|k:int|0<=k<rs.len() implies {
            let s=#[trigger] rs[k];let lane=bank@[k];let l=local(labels(next),s);
            &&& ring::position(s)==k && lane.owner()==s && lane.capacity()==cap(s)
            &&& lane.holds(l) && ring::backlog(l).len()<=cap(s)
        } by {
            if k!=j{
                assert(oldbank[k].owner()==rs[k] && ring::position(rs[k])==k);
                assert(rs[k]!=t);
                assert(labels(next).drop_last() =~=labels(h));assert(labels(next).last()==ob::erase(row.event));
                match ob::erase(row.event){Notice::Read(_,_)=>{}, Notice::Commit(_,_)=>{}, Notice::Issue(_,_)=>{},_=>{}}
                assert(local(labels(next),rs[k])==local(labels(h),rs[k]));
            }
        }
    }
    steps
}
pub fn run<G:Gate>(bank:&mut [Lane],input:&[Input],scratch:&mut[u8],g:&mut G,owner:Route,
    Ghost(rows):Ghost<Seq<Row>>,Ghost(rs):Ghost<Seq<Route>>,Ghost(cap):Ghost<spec_fn(Route)->nat>,Ghost(b):Ghost<nat>)
    ->(z:Report)
    requires rows.len()==input.len(),ob::valid(rows),rs.no_duplicates(),laid(old(bank)@,rs,cap,Seq::empty()),
        admitted(input@,rows,owner,old(g).rule(),old(g).state(),rs,cap,old(scratch).len() as nat),
    ensures final(g).rule()==old(g).rule(), finished(z,rows,owner,old(g).rule(),old(g).state(),final(g).state()),
        laid(final(bank)@,rs,cap,rows.take(z.taken as int)),registered(rows.take(z.taken as int),rs),
        ({let p=rows.take(z.taken as int);let t=crate::ring_transfer::Ticket{report:z,view:final(g).state()};
          ring::consumed(p)<=b ==> crate::ring_transfer::qualifies(t,rows,owner,old(g).rule(),old(g).state(),rs,cap,b)}),
        ({let p=rows.take(z.taken as int);
          &&& z.copies==2*ring::consumed(p)+ring::queued(labels(p),rs)
          &&& ring::consumed(p)<=b ==> z.copies<=2*b+ring::workspace(rs,cap)
          &&& forall|i:int|0<=i<z.taken ==> !cut(#[trigger] rows.take(i),owner,old(g).rule(),old(g).state()).done()
        }),
{
    let ghost prior=g.state();let ghost rule=g.rule();
    let mut i=0usize;let mut copies=0u128;
    assert(rows.take(0) =~= Seq::<Row>::empty());
    assert(word(rows.take(0),owner).len()==0);
    assert(prior.seen+word(rows.take(0),owner) =~=prior.seen);
    let mut halt=g.done();
    while i<input.len() && !halt
        invariant ob::valid(rows),rs.no_duplicates(),halt==g.state().done(),
            admitted(input@,rows,owner,rule,prior,rs,cap,scratch.len() as nat),
            rows.len()==input.len(),i<=rows.len(),scratch.len()==old(scratch).len(),
            g.rule()==rule,g.state()==cut(rows.take(i as int),owner,rule,prior),
            g.state().seen==prior.seen+word(rows.take(i as int),owner),
            copies==ring::model_steps(rows.take(i as int)),laid(bank@,rs,cap,rows.take(i as int)),
            registered(rows.take(i as int),rs),
            forall|j:int|0<=j<i ==> !cut(#[trigger] rows.take(j),owner,rule,prior).done(),
        decreases input.len()-i,
    {
        let ghost h=rows.take(i as int);let ghost row=rows[i as int];
        let ghost next=rows.take(i as int+1);
        let ghost oldview=g.state();
        proof{
            assert(next =~= h.push(row));prefix_valid(rows,i as int+1);append(h,row,owner);
            assert(input@[i as int].notice()==ob::erase(row.event));
        }
        let t=ring::address(&input[i]);let steps=advance(bank,&input[i],scratch,g,owner,Ghost(h),Ghost(row),Ghost(rs),Ghost(cap));
        proof{
            assert(ready(next,t,rs,cap,scratch.len() as nat));
            match ob::selected(row.event,owner){
                None=>{assert(word(next,owner)==word(h,owner));},
                Some(x)=>{
                    assert(word(next,owner).drop_last() =~=word(h,owner));
                    assert((prior.seen+word(h,owner)).push(x) =~=prior.seen+word(next,owner));
                }
            }
            assert forall|k:int|0<=k<next.len() implies rs.contains(ob::route(ob::erase(#[trigger]next[k].event))) by {
                if k<i{assert(next[k]==h[k]);}else{assert(next[k]==row);}
            }
            assert(next.drop_last() =~=h);assert(next.last()==row);
            assert(ring::model_steps(next)==copies+steps);
            assert(ring::model_steps(next)<=u128::MAX);
        }
        copies+=steps as u128;i+=1;halt=g.done();
    }
    let ghost h=rows.take(i as int);
    proof{
        prefix_valid(rows,i as int);ring::cost(h,rs);
        if ring::consumed(h)<=b{
            assert forall|k:int|0<=k<rs.len() implies ring::backlog(local(labels(h),#[trigger]rs[k])).len()<=cap(rs[k]) by {}
            ring::protocol_input_budget(h,rs,cap,b);
        }
    }
    Report{taken:i,copies}
}
}
}
