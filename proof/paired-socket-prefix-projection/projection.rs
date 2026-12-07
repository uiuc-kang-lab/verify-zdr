pub mod socket_prefix {
use super::*;
use stopped_public_observer::{cut, step, Cut, Item, PublicRule, Rule, Watch};
verus! {
pub const READ:u8=0;
pub const WRITE:u8=1;
pub const AVAILABLE:u8=2;
pub const HALF_CLOSE:u8=3;
pub const EOF:u8=4;

// An operation is published once it has returned at the peer. A read may
// carry an arbitrary byte group. An availability query carries a count only.
pub struct Op {pub lane:bool,pub kind:u8,pub bytes:Vec<u8>,pub count:u32}
pub open spec fn ended(raw:Seq<Op>,lane:bool)->bool decreases raw.len(){
    if raw.len()==0 {false} else {
        ended(raw.drop_last(),lane) || (raw.last().kind==EOF && raw.last().lane==lane)
    }
}
pub open spec fn word(raw:Seq<Op>)->Seq<Item<Op>> decreases raw.len(){
    if raw.len()==0 {Seq::empty()} else {
        let p=raw.drop_last();let x=raw.last();
        word(p).push(Item{token:x,terminal:x.kind==EOF && ended(p,!x.lane)})
    }
}
pub open spec fn read_bytes(xs:Seq<Item<Op>>,lane:bool)->Seq<u8> decreases xs.len(){
    if xs.len()==0 {Seq::empty()} else {
        let p=read_bytes(xs.drop_last(),lane);let op=xs.last().token;
        if op.kind==READ && op.lane==lane {p+op.bytes@} else {p}
    }
}
pub open spec fn receipt_prefix(xs:Seq<Item<Op>>,lane:bool)->Seq<u8>{
    let data=read_bytes(xs,lane);
    if data.len()<=82 {Seq::empty()} else {data.skip(82)}
}

pub proof fn append(raw:Seq<Op>,x:Op)
    ensures word(raw.push(x))==word(raw).push(Item{token:x,terminal:x.kind==EOF && ended(raw,!x.lane)}),
        forall|lane:bool| #[trigger]ended(raw.push(x),lane)
            ==(ended(raw,lane) || (x.kind==EOF && x.lane==lane)),
{
    assert(raw.push(x).drop_last() =~= raw);
}

pub proof fn availability_discloses_count_only(raw:Seq<Op>,lane:bool,x:Op)
    requires x.kind==AVAILABLE, x.bytes.len()==0,
    ensures ({let before=word(raw); let after=word(raw.push(x));
        &&& after.last().token.count==x.count && !after.last().terminal
        &&& read_bytes(after,lane)==read_bytes(before,lane)
        &&& receipt_prefix(after,lane)==receipt_prefix(before,lane)}),
{
    append(raw,x);assert(word(raw.push(x)).drop_last() =~= word(raw));
}

pub proof fn receipt_read(raw:Seq<Op>,lane:bool,x:Op)
    requires x.kind==READ, read_bytes(word(raw),lane).len()>=82,
    ensures ({let before=receipt_prefix(word(raw),lane);
        let after=receipt_prefix(word(raw.push(x)),lane);
        after==if x.lane==lane {before+x.bytes@}else{before}}),
{
    append(raw,x);let p=word(raw);let q=word(raw.push(x));
    assert(q.drop_last() =~= p);
    let data=read_bytes(p,lane);
    if x.lane==lane {
        assert(read_bytes(q,lane)==data+x.bytes@);
        assert(data.skip(82)+(x.bytes@) =~= (data+x.bytes@).skip(82));
        if data.len()==82 {assert(data.skip(82) =~= Seq::empty());}
        if read_bytes(q,lane).len()==82 {assert((data+x.bytes@).skip(82) =~= Seq::empty());}
    }
}

pub struct Port<K,R:PublicRule<K,Op>> {
    watch:Watch<K,Op,R>, eof0:bool, eof1:bool, raw:Ghost<Seq<Op>>
}
impl<K,R:PublicRule<K,Op>> Port<K,R> {
    pub closed spec fn history(&self)->Seq<Op>{self.raw@}
    pub closed spec fn seed(&self)->K{self.watch.key()}
    pub closed spec fn policy(&self)->Rule<K,Op>{self.watch.policy()}
    pub closed spec fn view(&self)->Cut<Op>{self.watch.view()}
    pub closed spec fn valid(&self)->bool{
        self.eof0==ended(self.raw@,false) && self.eof1==ended(self.raw@,true)
        && self.view()==cut(self.seed(),self.policy(),word(self.raw@))
    }
    pub fn new(seed:K,rule:R)->(p:Self)
        ensures p.valid(),p.history()==Seq::<Op>::empty(),p.seed()==seed,
            p.policy()==(|s:K,h:Seq<Item<Op>>|rule.test(s,h)),
    {Port{watch:Watch::new(seed,rule),eof0:false,eof1:false,raw:Ghost(Seq::empty())}}

    pub fn offer(&mut self,x:Op)->(accepted:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).policy()==old(self).policy(),final(self).seed()==old(self).seed(),
            accepted==!old(self).view().done(),
            final(self).history()==if accepted {old(self).history().push(x)} else {old(self).history()},
    {
        let (_,stop,terminal)=self.watch.results();
        if stop || terminal {return false;}
        let end=x.kind==EOF && if x.lane {self.eof0}else{self.eof1};
        proof{append(self.raw@,x);}
        if x.kind==EOF {if x.lane {self.eof1=true;}else{self.eof0=true;}}
        self.watch.observe(Item{token:x,terminal:end});
        proof{
            self.raw=Ghost(self.raw@.push(x));
            let added=word(self.raw@);
            assert(added.drop_last() =~= word(old(self).raw@));
            assert(added.last()==Item{token:x,terminal:end});
        }
        true
    }

    pub fn observed(&self)->(r:(&[Item<Op>],bool,bool))
        ensures r.0@==self.view().seen,r.1==self.view().by_rule,r.2==self.view().terminal,
    {self.watch.results()}
}

pub fn receipt(rows:&[Item<Op>],lane:bool)->(found:Vec<u8>)
    ensures found@==receipt_prefix(rows@,lane),
{
    let mut data:Vec<u8>=Vec::new();
    for i in 0..rows.len()
        invariant data@==read_bytes(rows@.take(i as int),lane),
    {
        let x=&rows[i].token;
        if x.kind==READ && x.lane==lane { data.extend_from_slice(x.bytes.as_slice()); }
        proof{let q=rows@.take(i+1);assert(q.drop_last() =~= rows@.take(i as int));assert(q.last()==rows@[i as int]);}
    }
    assert(rows@.take(rows.len() as int) =~= rows@);
    let mut result=Vec::new();
    if data.len()>82 {
        for j in 82..data.len()
            invariant result@==data@.subrange(82,j as int),
        {
            result.push(data[j]);
            assert(data@.subrange(82,j as int).push(data@[j as int]) =~= data@.subrange(82,j+1));
        }
        assert(result@ =~= data@.skip(82));
    }
    result
}

// Both live release policies consult only the receipt prefix already published
// on the sibling socket. An available-byte count is never an input here.
pub fn release_guards(rows:&[Item<Op>])->(guards:(bool,bool))
    ensures ({let seen=receipt_prefix(rows@,true);
        &&& guards.0 == (seen==seq![0u8,0u8,0u8,32u8])
        &&& guards.1 == (seen.len()==36)}),
{
    let data=receipt(rows,true);
    let early=data.len()==4 && data[0]==0 && data[1]==0 && data[2]==0 && data[3]==32;
    if early {assert(data@ =~= seq![0u8,0u8,0u8,32u8]);}
    (early,data.len()==36)
}

pub struct Limit;
impl PublicRule<usize,Op> for Limit {
    open spec fn test(&self,limit:usize,h:Seq<Item<Op>>)->bool{h.len()>=limit}
    fn decide(&self,limit:&usize,h:&[Item<Op>])->(yes:bool){h.len()>=*limit}
}
}
}
