pub mod literal_decoder {
use super::*;
use literal_observation::{self as obs,Fill,Full,State,view,raw};
use application_prefix::Word;
use stopped_public_observer::{Transfer,Item,Cut,Rule,PublicRule,cut,step};
use online_prefix::End;
verus! {
pub trait LiteralRule {
    spec fn test(&self,h:Word<Full>)->bool;
    fn decide(&self,h:&[Item<Transfer>])->(v:bool) ensures v==self.test(raw(h@));
}
pub struct ByteStop {pub limit:usize,pub at:usize,pub offset:usize,pub byte:u8}
impl LiteralRule for ByteStop {
    open spec fn test(&self,h:Word<Full>)->bool {
        h.len()>=self.limit || (0<h.len()==self.at && self.offset<h.last().token.bytes.len() &&
            h.last().token.bytes[self.offset as int]==self.byte)
    }
    fn decide(&self,h:&[Item<Transfer>])->(v:bool) {
        assert(raw(h@).len()==h.len());
        if h.len()>=self.limit{return true;}
        if h.len()!=self.at || h.len()==0{return false;}
        let x=&h[h.len()-1].token;
        assert(raw(h@).last()==Item{token:view(x),terminal:h@[h.len()-1].terminal});
        self.offset<x.bytes.len() && x.bytes[self.offset]==self.byte
    }
}
pub struct Row {pub past:Vec<Item<Transfer>>,pub need:u32,pub value:Transfer}
pub struct Book {pub rows:Vec<Row>}
pub open spec fn find(bs:Seq<Row>,h:Word<Full>,k:u32)->Option<Full> decreases bs.len(){
    if bs.len()==0 {None}else{let b=bs.last();if b.need==k && raw(b.past@)==h {Some(view(&b.value))}else{find(bs.drop_last(),h,k)}}
}
pub open spec fn compiled(b:&Book)->Fill{|h:Word<Full>,k:u32|find(b.rows@,h,k)}
fn same(a:&Transfer,b:&Transfer)->(out:bool) ensures out==(view(a)==view(b)){
    if a.kind!=b.kind || a.phase!=b.phase || a.source!=b.source || a.destination!=b.destination ||
       a.bytes.len()!=b.bytes.len(){return false;}
    for i in 0..a.bytes.len() invariant a.bytes.len()==b.bytes.len(),
        forall|j:int|0<=j<i ==> a.bytes@[j]==b.bytes@[j] {
        if a.bytes[i]!=b.bytes[i]{return false;}
    }
    assert(a.bytes@ =~= b.bytes@);true
}
fn same_history(a:&[Item<Transfer>],b:&[Item<Transfer>])->(ok:bool) ensures ok==(raw(a@)==raw(b@)){
    assert(raw(a@).len()==a.len() && raw(b@).len()==b.len());
    if a.len()!=b.len(){return false;}
    for i in 0..a.len() invariant a.len()==b.len(),forall|j:int|0<=j<i ==> #[trigger]raw(a@)[j]==raw(b@)[j]{
        assert(raw(a@)[i as int]==Item{token:view(&a@[i as int].token),terminal:a@[i as int].terminal});
        assert(raw(b@)[i as int]==Item{token:view(&b@[i as int].token),terminal:b@[i as int].terminal});
        if a[i].terminal!=b[i].terminal || !same(&a[i].token,&b[i].token){return false;}
    }
    assert(raw(a@) =~= raw(b@));true
}
fn duplicate(x:&Transfer)->(out:Transfer) ensures view(&out)==view(x) {
    let mut bytes=Vec::new();bytes.extend_from_slice(x.bytes.as_slice());assert(bytes@ =~=x.bytes@);
    Transfer{kind:x.kind,phase:x.phase,source:x.source,destination:x.destination,bytes}
}
fn clone_word(h:&[Item<Transfer>])->(v:Vec<Item<Transfer>>) ensures raw(v@)==raw(h@){
    let mut v=Vec::new();for i in 0..h.len() invariant raw(v@)==raw(h@).take(i as int){
        let ghost before=v@;
        v.push(Item{token:duplicate(&h[i].token),terminal:h[i].terminal});
        proof{append_raw(before,v@.last());assert(before.push(v@.last()) =~=v@);}
        assert(raw(v@) =~= raw(h@).take(i as int+1));
    }
    assert(raw(h@).take(h.len() as int) =~=raw(h@));v
}
proof fn append_raw(h:Word<Transfer>,a:Item<Transfer>)
    ensures raw(h.push(a))==raw(h).push(Item{token:view(&a.token),terminal:a.terminal}),
{assert(raw(h.push(a)) =~= raw(h).push(Item{token:view(&a.token),terminal:a.terminal}));}
impl Book {
    fn lookup(&self,h:&[Item<Transfer>],k:u32)->(out:Option<&Transfer>)
        ensures match out{None=>compiled(self)(raw(h@),k).is_none(),Some(x)=>compiled(self)(raw(h@),k)==Some(view(x))},
    {
        let mut i=self.rows.len();assert(self.rows@.take(i as int) =~=self.rows@);
        while i>0 invariant i<=self.rows.len(),find(self.rows@.take(i as int),raw(h@),k)==find(self.rows@,raw(h@),k),
            decreases i,
        {
            let j=i-1;let b=&self.rows[j];assert(self.rows@.take(i as int).last()==*b);
            if k==b.need && same_history(h,b.past.as_slice()){return Some(&b.value);}
            assert(self.rows@.take(i as int).drop_last() =~=self.rows@.take(j as int));i=j;
        }
        None
    }
}
pub struct Data {pub seen:Vec<Item<Transfer>>,pub by_rule:bool,pub terminal:bool,pub missing:bool}
impl Data {
    pub open spec fn state(&self)->State{State{cut:Cut{seen:raw(self.seen@),by_rule:self.by_rule,terminal:self.terminal},missing:self.missing}}
    fn publish<R:LiteralRule>(&mut self,r:&R,x:&Transfer,end:bool)
        requires !obs::closed(old(self).state()),
        ensures !final(self).missing && final(self).state().cut==
            step((),|k:(),h:Word<Full>|r.test(h),old(self).state().cut,Item{token:view(x),terminal:end}),
    {
        let ghost before=self.seen@;self.seen.push(Item{token:duplicate(x),terminal:end});
        proof{append_raw(before,self.seen@.last());assert(before.push(self.seen@.last()) =~=self.seen@);}self.terminal=end;self.by_rule=r.decide(self.seen.as_slice());
    }
}
pub struct Adapter<'a,R:LiteralRule>{pub book:&'a Book,pub prior:&'a [Item<Transfer>],pub rule:&'a R}
impl<'a,R:LiteralRule> Adapter<'a,R>{
    pub open spec fn policy(&self)->Rule<(),Full>{|s:(),h:Word<Full>|self.rule.test(h)}
    pub open spec fn base(&self)->Cut<Full>{cut((),self.policy(),raw(self.prior@))}
    pub fn rebuild(&self,codes:&[Item<u32>])->(data:Data)
        ensures data.state()==obs::replay(compiled(self.book),self.policy(),self.base(),codes@),
    {
        let seen=Vec::new();let by_rule=self.rule.decide(seen.as_slice());
        assert(raw(seen@) =~= Seq::<Item<Full>>::empty());
        let mut data=Data{seen,by_rule,terminal:false,missing:false};
        let ghost r=self.policy();
        assert(r =~= (|k:(),h:Word<Full>|self.rule.test(h)));
        assert(raw(self.prior@).take(0) =~= Seq::<Item<Full>>::empty());
        for i in 0..self.prior.len() invariant r==self.policy(),!data.missing,data.state().cut==cut((),r,raw(self.prior@).take(i as int)){
            let x=&self.prior[i];let ghost next=raw(self.prior@).take(i as int+1);
            assert(next.drop_last() =~=raw(self.prior@).take(i as int));assert(next.last()==Item{token:view(&x.token),terminal:x.terminal});
            let ghost prev=data.state();
            if !data.by_rule && !data.terminal{data.publish(self.rule,&x.token,x.terminal);}
            assert(r =~= (|k:(),h:Word<Full>|self.rule.test(h)));
            assert(data.state().cut==step((),r,prev.cut,next.last()));
            assert(data.state().cut==cut((),r,next));
        }
        assert(raw(self.prior@).take(self.prior.len() as int) =~=raw(self.prior@));
        let ghost fill=compiled(self.book);let ghost prior=self.base();
        for i in 0..codes.len() invariant fill==compiled(self.book),r==self.policy(),prior==self.base(),data.state()==obs::replay(fill,r,prior,codes@.take(i as int)){
            let x=&codes[i];let ghost next=codes@.take(i as int+1);
            assert(next.drop_last() =~= codes@.take(i as int));assert(next.last()==*x);
            let ghost prev=data.state();
            if !data.missing && !data.by_rule && !data.terminal {
                match self.book.lookup(data.seen.as_slice(),x.token){
                  Some(v)=>{assert(native_receipt::allowed(v)==obs::allowed(view(v)) && native_receipt::atom(v)==obs::code(view(v)));if native_receipt::encode(v)==Some(x.token) {data.publish(self.rule,v,x.terminal);}else{data.missing=true;}},
                  None=>data.missing=true,
                }
            }
            assert(r =~= (|k:(),h:Word<Full>|self.rule.test(h)));
            assert(data.state()==obs::apply(fill,r,prev,*x));
        }
        assert(codes@.take(codes.len() as int) =~= codes@);data
    }
}
impl<'a,R:LiteralRule> PublicRule<(),u32> for Adapter<'a,R>{
    open spec fn test(&self,s:(),h:Word<u32>)->bool {obs::coarse(compiled(self.book),self.policy(),self.base())(s,h)}
    fn decide(&self,_:&(),h:&[Item<u32>])->(out:bool){
        let data=self.rebuild(h);data.missing || data.by_rule || data.terminal
    }
}
pub enum Outcome { Rejected(Vec<Item<Transfer>>), Answer(Data,End) }
pub fn observe<R:LiteralRule>(driver:&common_driver::Driver,book:&Book,prior:&[Item<Transfer>],
    rule:&R,draw:u32,bits:&[bool])->(result:Outcome)
    requires driver.shape(),bits.len()<=u32::MAX,
    ensures ({let full=|s:(),h:Word<Full>|rule.test(h);let held=cut((),full,raw(prior@));
        let model=obs::coarse(compiled(book),full,held);let rank=online_entropy::rank(common_driver::WORDS as nat,driver.total as nat,draw as nat);
        match rank{None=>result matches Outcome::Rejected(prefix) && raw(prefix@)==raw(prior@),Some(j)=>{
            let run=online_prefix::walk(driver.table(),0,driver.total as nat,j,bits@,(),model,cut((),model,Seq::empty()));
            result matches Outcome::Answer(data,end) && end==run.end && data.state()==obs::replay(compiled(book),full,held,run.cut.seen)
        }}}),
{
    let adapter=Adapter{book,prior,rule};
    let ghost full=|s:(),h:Word<Full>|rule.test(h);let ghost held=cut((),full,raw(prior@));let ghost model=obs::coarse(compiled(book),full,held);
    assert(full =~= adapter.policy());assert(held==adapter.base());
    assert((|s:(),h:Word<u32>|adapter.test(s,h)) =~= model);
    let (prefix,result)=driver.observe(clone_word(prior),draw,bits,adapter);
    match result {
        None=>Outcome::Rejected(prefix),
        Some((watch,counts))=>{let (seen,_,_)=watch.results();let replay=Adapter{book,prior,rule};Outcome::Answer(replay.rebuild(seen),counts.end)}
    }
}
}
}
