pub mod fragment_driver {
use super::*;
use literal_observation::{self as obs, Full, Fill, State};
use application_prefix::Word;
use stopped_public_observer::{Cut, Item, Rule, Transfer};
verus! {

// One return of a positive-demand read on the selected second-flight socket.
// An empty item is an observed EOF for this owner; it is not a global terminal event.
pub open spec fn event(bytes: Seq<u8>) -> Item<Full> {
    Item { token: Full { kind: 0, phase: 1, source: 0, destination: 1, bytes }, terminal: false }
}

pub open spec fn bytes(h: Word<Full>) -> Seq<u8> decreases h.len() {
    if h.len() == 0 { Seq::empty() } else { bytes(h.drop_last()) + h.last().token.bytes }
}

pub open spec fn want(offset: int) -> int {
    if offset < 4 { 4 - offset } else { 52 - offset }
}

pub open spec fn frame(w: Seq<u8>) -> bool {
    w.len() == 52 && w.take(4) == seq![0u8,0,0,48]
}

pub open spec fn legal(h: Word<Full>) -> bool decreases h.len() {
    if h.len() == 0 { true } else {
        let p = h.drop_last();
        let offset = bytes(p).len();
        let data = h.last().token.bytes;
        &&& legal(p)
        &&& p.len() == 0 || p.last().token.bytes.len() > 0
        &&& offset < 52 && data.len() <= want(offset as int)
        &&& h.last() == event(data)
    }
}

// The prior may contain arbitrary public transfers. Only subsequently returned data
// belongs to the selected read. The full previous word remains visible to its rule.
pub open spec fn returned(prior: Cut<Full>, c: Cut<Full>) -> Seq<u8> {
    bytes(c.seen).skip(bytes(prior.seen).len() as int)
}

pub open spec fn fill(reference: Seq<u8>, prior: Cut<Full>) -> Fill {
    |seen: Word<Full>, wire_code: u32| {
        let offset = bytes(seen).len() - bytes(prior.seen).len();
        let count = (wire_code & 65535u32) as u16;
        if 0 <= offset < 52 && count <= want(offset) && offset + count <= reference.len()
            && native_receipt::pack(0,1,0,1,count) == wire_code {
            Some(event(reference.subrange(offset,offset + count)).token)
        } else { None }
    }
}

proof fn append(h: Word<Full>, x: Item<Full>)
    ensures bytes(h.push(x)) == bytes(h) + x.token.bytes
{ assert(h.push(x).drop_last() =~= h); }

proof fn slice_join(base: Seq<u8>, part: Seq<u8>, reference: Seq<u8>)
    requires base.len() + part.len() <= reference.len()
    ensures (base+part).is_prefix_of(reference) ==
        (base.is_prefix_of(reference) && part == reference.subrange(base.len() as int,base.len() as int+part.len()))
{
    let n = base.len() as int;
    let m = base.len() as int+part.len();
    let r = reference.take(m);
    assert(r.take(n) =~= reference.take(n));
    assert(r.skip(n) =~= reference.subrange(n,m));
    assert((base+part).take(n) =~= base);
    assert((base+part).skip(n) =~= part);
    assert(r.take(n)+r.skip(n) =~= r);
}

pub proof fn stopped(reference: Seq<u8>, prior: Cut<Full>, rule: Rule<(),Full>, h: Word<Full>)
    requires frame(reference), legal(h),
    ensures ({
        let c = obs::literal((),rule,prior,h);
        let data = returned(prior,c);
        &&& bytes(h).len() <= 52
        &&& prior.seen.is_prefix_of(c.seen)
        &&& bytes(prior.seen) + data == bytes(c.seen)
        &&& data.is_prefix_of(bytes(h))
        &&& !c.done() ==> data == bytes(h)
        &&& obs::first(fill(reference,prior),rule,prior,h).is_none() == data.is_prefix_of(reference)
    }),
    decreases h.len(),
{
    let f = fill(reference,prior);
    if h.len() == 0 {
        assert(bytes(prior.seen).skip(bytes(prior.seen).len() as int) =~= Seq::<u8>::empty());
        assert(bytes(prior.seen)+Seq::<u8>::empty() =~= bytes(prior.seen));
    } else {
        let p = h.drop_last();
        let x = h.last();
        let part = x.token.bytes;
        let old = obs::literal((),rule,prior,p);
        let c = obs::literal((),rule,prior,h);
        let seen = returned(prior,old);
        stopped(reference,prior,rule,p);
        if old.done() {
            assert(bytes(h).take(seen.len() as int) =~= bytes(p).take(seen.len() as int));
        } else {
            assert(x == event(part));
            native_receipt::unpack(0,1,0,1,part.len() as u16);
            assert((part.len() as u16) as nat == part.len());
            let start = bytes(p).len() as int;
            assert(f(old.seen,obs::code(x.token)) ==
                Some(event(reference.subrange(start,start+part.len())).token));
            append(old.seen,x);
            assert(c.seen.take(prior.seen.len() as int) =~= old.seen.take(prior.seen.len() as int));
            assert(bytes(c.seen).skip(bytes(prior.seen).len() as int) =~= seen+part);
            assert(bytes(prior.seen)+(seen+part) =~= bytes(c.seen));
            slice_join(seen,part,reference);
        }
    }
}

// An actual zero read changes the addressed observation even though it contributes
// no bytes. A cutoff before its return retains exactly the preceding public history.
pub proof fn eof_visible(reference:Seq<u8>, prior:Cut<Full>, rule:Rule<(),Full>, h:Word<Full>)
    requires frame(reference), legal(h.push(event(Seq::empty()))),
        !obs::literal((),rule,prior,h).done(),
    ensures ({
        let old=obs::literal((),rule,prior,h);
        let next=h.push(event(Seq::empty()));
        let after=obs::literal((),rule,prior,next);
        &&& after.seen==old.seen.push(event(Seq::empty())) && after.seen!=old.seen
        &&& !after.terminal && after.by_rule==rule((),after.seen)
        &&& returned(prior,after)==returned(prior,old)
        &&& obs::first(fill(reference,prior),rule,prior,next)==obs::first(fill(reference,prior),rule,prior,h)
    })
{
    let end=event(Seq::empty());
    let next=h.push(end);
    let old=obs::literal((),rule,prior,h);
    assert(next.drop_last() =~= h);
    stopped(reference,prior,rule,h);
    stopped(reference,prior,rule,next);
    append(old.seen,end);
    assert(bytes(old.seen)+end.token.bytes =~= bytes(old.seen));
    if obs::first(fill(reference,prior),rule,prior,h).is_some() {} else {}
}

pub open spec fn visible_errors<T>(l: Law<T>, w: spec_fn(T)->Word<Full>,
    reference: Seq<u8>, prior: Cut<Full>, rule: Rule<(),Full>) -> nat {
    stopped_public_law::yes(l, |a:T|!returned(prior,obs::literal((),rule,prior,w(a))).is_prefix_of(reference))
}

proof fn same_mass<T>(l: Law<T>, f: spec_fn(T)->bool, g: spec_fn(T)->bool)
    requires forall|i:int| 0<=i<l.len() && (#[trigger]l[i]).1>0 ==> f(l[i].0)==g(l[i].0),
    ensures stopped_public_law::yes(l,f)==stopped_public_law::yes(l,g),
    decreases l.len(),
{
    let a=|x:T| if f(x){1nat}else{0nat};
    let b=|x:T| if g(x){1nat}else{0nat};
    assert(stopped_public_law::yes(l,f)==expectation(l,a));
    assert(stopped_public_law::yes(l,g)==expectation(l,b));
    if l.len()>0 {
        let p=l.drop_last();
        assert forall|i:int| 0<=i<p.len() && (#[trigger]p[i]).1>0 implies f(p[i].0)==g(p[i].0) by {assert(p[i]==l[i]);}
        same_mass(p,f,g);
        assert(stopped_public_law::yes(p,f)==expectation(p,a));
        assert(stopped_public_law::yes(p,g)==expectation(p,b));
        assert(l.last()==l[l.len()-1]);
        let (x,n)=l.last();
        if n==0 {assert(n*a(x)==0 && n*b(x)==0);}else{assert(a(x)==b(x));}
    }
}

pub proof fn counted<T>(l: Law<T>, w: spec_fn(T)->Word<Full>,
    reference: Seq<u8>, prior: Cut<Full>, rule: Rule<(),Full>, test: spec_fn(State)->bool)
    requires frame(reference),
        forall|i:int| 0<=i<l.len() && (#[trigger]l[i]).1>0 ==> legal(w(l[i].0)),
    ensures ({
        let f = fill(reference,prior);
        let e = visible_errors(l,w,reference,prior,rule);
        let test_code = obs::tester(f,rule,prior,test);
        let actual = obs::accepts(l,w,rule,prior,test);
        let decoded = stopped_public_law::yes(l,|a:T|
            test_code(stopped_public_observer::cut((),obs::coarse(f,rule,prior),obs::project(w(a)))));
        &&& obs::errors(l,w,f,rule,prior) == e
        &&& e<=weight(l) && actual<=decoded+e && decoded<=actual+e
    }),
    decreases l.len(),
{
    let f = fill(reference,prior);
    let coded = |a:T|obs::project(w(a));
    obs::counted(l,w,coded,f,rule,prior,test);
    let truncated=|a:T|!returned(prior,obs::literal((),rule,prior,w(a))).is_prefix_of(reference);
    let first=|a:T|obs::first(f,rule,prior,w(a)).is_some();
    assert forall|i:int| 0<=i<l.len() && (#[trigger]l[i]).1>0 implies first(l[i].0)==truncated(l[i].0)
        by { stopped(reference,prior,rule,w(l[i].0)); }
    same_mass(l,first,truncated);
    assert(obs::errors(l,w,f,rule,prior)==stopped_public_law::yes(l,first));
    assert(visible_errors(l,w,reference,prior,rule)==stopped_public_law::yes(l,truncated));
    let te=obs::tester(f,rule,prior,test);
    let cr=obs::coarse(f,rule,prior);
    assert((|a:T|te(stopped_public_observer::cut((),cr,coded(a)))) =~=
           (|a:T|te(stopped_public_observer::cut((),cr,obs::project(w(a))))));
}

// Streaming public primitive: the caller supplies only its fixed public reference,
// already-consumed count, and the length-bearing label of the current read.
pub fn predict(reference: &[u8], offset: usize, code: u32) -> (value: Option<Transfer>)
    requires reference.len()==52,
    ensures ({
        let n=(code & 65535u32) as u16;
        let ok=offset<52 && n<=want(offset as int) && native_receipt::pack(0,1,0,1,n)==code;
        &&& value.is_some()==ok
        &&& value matches Some(t) ==> obs::view(&t)==event(reference@.subrange(offset as int,offset+n)).token
    })
{
    assert((code & 65535u32) <= 65535u32) by(bit_vector);
    let count=(code & 65535) as u16;
    if offset>=52 { return None; }
    let demand=if offset<4 {4-offset} else {52-offset};
    if count as usize>demand {return None;}
    let expected=((1u32<<22)|(1u32<<16))|(count as u32);
    proof {
        reveal(native_receipt::pack);
        assert(native_receipt::pack(0,1,0,1,count)==expected) by(bit_vector)
            requires expected==((1u32<<22)|(1u32<<16))|(count as u32);
    }
    if code!=expected {return None;}
    let mut bytes=Vec::new();
    let part=&reference[offset..offset+count as usize];
    bytes.extend_from_slice(part);
    assert(bytes@ =~= reference@.subrange(offset as int,offset+count));
    Some(Transfer{kind:0,phase:1,source:0,destination:1,bytes})
}

pub struct Cursor { pub consumed:usize, pub eof:bool }
pub enum Prediction { Closed, Unsupported, Returned(Transfer) }

impl Cursor {
    pub fn new() -> (cursor: Self) ensures cursor.consumed==0 && !cursor.eof {
        Cursor {consumed:0,eof:false}
    }

    // Called on a returned length only; a pending read performs no transition.
    pub fn on_return(&mut self, reference:&[u8], code:u32) -> (p:Prediction)
        requires reference.len()==52, old(self).consumed<=52,
        ensures ({
            let start=old(self).consumed;
            let n=(code & 65535u32) as u16;
            let supported=n<=want(start as int) && code==native_receipt::pack(0,1,0,1,n);
            &&& final(self).consumed<=52
            &&& match p {
                Prediction::Closed => (old(self).eof || start==52) && *final(self)==*old(self),
                Prediction::Unsupported => !old(self).eof && start<52 && !supported && *final(self)==*old(self),
                Prediction::Returned(t) => !old(self).eof && start<52 && supported &&
                    obs::view(&t)==event(reference@.subrange(start as int,start+n)).token &&
                    final(self).consumed==start+n && final(self).eof==(n==0)
            }
        })
    {
        if self.eof || self.consumed==52 {return Prediction::Closed;}
        match predict(reference,self.consumed,code) {
            None=>Prediction::Unsupported,
            Some(t)=>{
                let n=t.bytes.len();
                self.consumed+=n;
                self.eof=n==0;
                Prediction::Returned(t)
            }
        }
    }
}

pub proof fn running_lookup(reference:Seq<u8>,prior:Cut<Full>,seen:Word<Full>,offset:nat,code:u32)
    requires reference.len()==52,offset==bytes(seen).len()-bytes(prior.seen).len(),offset<52,
    ensures ({
        let n=(code & 65535u32) as u16;
        let supported=n<=want(offset as int) && code==native_receipt::pack(0,1,0,1,n);
        fill(reference,prior)(seen,code)==if supported {
            Some(event(reference.subrange(offset as int,offset as int+n)).token)
        } else {None}
    })
{}
}
}
