//! Reconstruct stopped receipt reads from addressed FIFO and local return events.
use vstd::prelude::*;
use crate::{history_laws as law,receipt_laws as rc};

verus! {

pub enum Phase { Reading, Ready(bool), Returned(bool) }
pub struct Reader {
    pub expected: Seq<u8>,
    pub queue: Seq<u8>,
    pub read: Seq<u8>,
    pub target: nat,
    pub closed: bool,
    pub phase: Phase,
}
pub enum Op { Forward(Seq<u8>), HalfClose, Data(nat), Eof, Interrupted, Error, Return }
pub struct Event { pub address: nat, pub op: Op }

pub open spec fn initial(expected:Seq<u8>)->Reader {
    Reader{expected,queue:seq![],read:seq![],target:4,closed:false,phase:Phase::Reading}
}
pub open spec fn valid(s:Reader)->bool {
    &&& s.expected.len()==36 && s.expected.take(4)==seq![0u8,0u8,0u8,32u8]
    &&& s.read.len()<=s.target<=36 && s.read.len()<=s.queue.len()
    &&& s.read==s.queue.take(s.read.len() as int)
    &&& match s.phase {
        Phase::Reading=>s.read.len()<s.target,
        Phase::Ready(b)|Phase::Returned(b)=>b==(s.read==s.expected),
    }
}
pub open spec fn body(header:Seq<u8>)->nat recommends header.len()==4 {
    header[0] as nat*16777216+header[1] as nat*65536+header[2] as nat*256+header[3] as nat
}
pub open spec fn enabled(s:Reader,op:Op)->bool {
    match op {
        Op::Forward(_)|Op::HalfClose=>!s.closed,
        Op::Data(n)=>s.phase==Phase::Reading && n>0 && s.read.len()+n<=s.target
                     && s.read.len()+n<=s.queue.len(),
        Op::Eof=>s.phase==Phase::Reading && s.closed && s.read.len()==s.queue.len(),
        Op::Error|Op::Interrupted=>s.phase==Phase::Reading,
        Op::Return=>s.phase is Ready,
    }
}
pub open spec fn next(s:Reader,op:Op)->Reader {
    match op {
        Op::Forward(data)=>Reader{queue:s.queue+data,..s},
        Op::HalfClose=>Reader{closed:true,..s},
        Op::Data(n)=>{
            let bytes=s.queue.take((s.read.len()+n) as int);
            if bytes.len()<s.target {Reader{read:bytes,..s}}
            else if s.target==4 && 1<=body(bytes)<=32 {
                Reader{read:bytes,target:4+body(bytes),..s}
            } else {
                Reader{read:bytes,phase:Phase::Ready(bytes==s.expected),..s}
            }
        },
        Op::Eof|Op::Error=>Reader{phase:Phase::Ready(false),..s},
        Op::Interrupted=>s,
        Op::Return=>match s.phase {
            Phase::Ready(b)=>Reader{phase:Phase::Returned(b),..s},
            _=>s,
        },
    }
}
pub proof fn preserve(s:Reader,op:Op)
    requires valid(s),enabled(s,op), ensures valid(next(s,op)),
{
    if let Op::Forward(data)=op {
        assert((s.queue+data).take(s.read.len() as int) =~= s.read);
    }
}
pub open spec fn replay(start:Seq<Reader>,events:Seq<Event>)->Option<Seq<Reader>>
    decreases events.len(),
{
    if events.len()==0 {Some(start)} else {
        let e=events.last();
        match replay(start,events.drop_last()) {
            Some(s) if e.address<s.len() && enabled(s[e.address as int],e.op)=>
                Some(s.update(e.address as int,next(s[e.address as int],e.op))),
            _=>None,
        }
    }
}
// This fold reads only the addressed subsequence, in its original order.
pub open spec fn local(start:Reader,id:nat,events:Seq<Event>)->Reader decreases events.len() {
    if events.len()==0 {start} else {
        let s=local(start,id,events.drop_last());
        if events.last().address==id {next(s,events.last().op)} else {s}
    }
}
pub proof fn addressed(start:Seq<Reader>,events:Seq<Event>)
    requires forall|i:int| 0<=i<start.len() ==> valid(#[trigger] start[i]),
    ensures replay(start,events) matches Some(s) ==> {
        &&& s.len()==start.len()
        &&& forall|i:int| 0<=i<s.len() ==> valid(#[trigger] s[i])
                && s[i]==local(start[i],i as nat,events)
    },
    decreases events.len(),
{
    if events.len()>0 {
        let p=events.drop_last();let e=events.last();let j=e.address as int;
        addressed(start,p);
        if let Some(s)=replay(start,p) {
            if j<s.len() && enabled(s[j],e.op) {
                preserve(s[j],e.op);
                let out=s.update(j,next(s[j],e.op));
                assert forall|i:int| 0<=i<out.len() implies valid(#[trigger] out[i])
                    && out[i]==local(start[i],i as nat,events) by {
                    assert(s[i]==local(start[i],i as nat,p));
                }
            }
        }
    }
}
pub open spec fn parts(s:Reader,ns:Seq<nat>)->Option<Reader> decreases ns.len() {
    if ns.len()==0 {Some(s)} else {
        let n=ns.last();
        match parts(s,ns.drop_last()) {
            Some(x) if enabled(x,Op::Data(n))=>Some(next(x,Op::Data(n))),
            _=>None,
        }
    }
}
pub open spec fn total(ns:Seq<nat>)->nat decreases ns.len() {
    if ns.len()==0 {0} else {total(ns.drop_last())+ns.last()}
}
// Probes at two offsets establish aggregate progress even when the kernel
// divides that progress into several reads within the current demand.
pub proof fn fragmented(s:Reader,ns:Seq<nat>)
    requires valid(s),ns.len()>0,enabled(s,Op::Data(total(ns))),
        forall|j:int| 0<=j<ns.len() ==> #[trigger] ns[j]>0,
    ensures parts(s,ns)==Some(next(s,Op::Data(total(ns)))),
    decreases ns.len(),
{
    let p=ns.drop_last();
    if p.len()>0 {
        let pp=p.drop_last();
        assert(p.last()==ns[p.len()-1]);
        assert(total(p)==total(pp)+p.last());
        assert forall|j:int| 0<=j<p.len() implies #[trigger] p[j]>0 by {assert(p[j]==ns[j]);}
        assert(ns.last()==ns[ns.len()-1]);
        fragmented(s,p);
        let x=next(s,Op::Data(total(p)));
        assert(s.read.len()+total(p)<s.target);
        assert(x.read.len()==s.read.len()+total(p));
        assert(x.phase==Phase::Reading && x.target==s.target && x.queue==s.queue);
        assert(enabled(x,Op::Data(ns.last())));
        assert(x.read.len()+ns.last()==s.read.len()+total(ns));
        assert(next(x,Op::Data(ns.last()))==next(s,Op::Data(total(ns))));
        assert(parts(s,ns)==Some(next(x,Op::Data(ns.last()))));

    } else {assert(p =~= Seq::empty());assert(total(p)==0 && parts(s,p)==Some(s));}
}

// Move a prefix of the addressed transfer's own honest receipt. Other
// operations record exactly the socket and service outcomes selected.
pub enum Input { Offer(nat), Close, Read(nat), Eof, Retry, Error, Return }
pub struct Move { pub address:nat, pub input:Input }
pub struct View {
    pub queued:nat, pub read:nat, pub target:nat, pub closed:bool, pub phase:Phase,
}
pub open spec fn view(s:Reader)->View {
    View{queued:s.queue.len(),read:s.read.len(),target:s.target,closed:s.closed,phase:s.phase}
}
pub open spec fn views(xs:Seq<Reader>)->Seq<View> { Seq::new(xs.len(),|i:int|view(xs[i])) }
pub open spec fn honest(s:Reader)->bool {
    valid(s) && s.queue.len()<=36 && s.queue==s.expected.take(s.queue.len() as int)
}
pub open spec fn command(s:Reader,i:Input)->Op {
    match i {
        Input::Offer(n)=>Op::Forward(s.expected.subrange(s.queue.len() as int,(s.queue.len()+n) as int)),
        Input::Close=>Op::HalfClose,Input::Read(n)=>Op::Data(n),Input::Eof=>Op::Eof,
        Input::Retry=>Op::Interrupted,Input::Error=>Op::Error,Input::Return=>Op::Return,
    }
}
pub open spec fn allowed(s:Reader,i:Input)->bool {
    (i matches Input::Offer(n) ==> s.queue.len()+n<=36) && enabled(s,command(s,i))
}
proof fn honest_step(s:Reader,i:Input)
    requires honest(s),allowed(s,i),
    ensures honest(next(s,command(s,i))),
{
    let op=command(s,i);
    preserve(s,op);
    if let Input::Offer(n)=i {
        let q=s.queue+s.expected.subrange(s.queue.len() as int,(s.queue.len()+n) as int);
        assert(q =~= s.expected.take((s.queue.len()+n) as int));
    }
}
pub proof fn same_step(l:Reader,r:Reader,i:Input)
    requires honest(l),honest(r),view(l)==view(r),
    ensures allowed(l,i)==allowed(r,i), allowed(l,i) ==> {
        let x=next(l,command(l,i));let y=next(r,command(r,i));
        honest(x) && honest(y) && view(x)==view(y)
    },
{
    if allowed(l,i) {
        honest_step(l,i);honest_step(r,i);
        if let Input::Read(n)=i {
            let k=(l.read.len()+n) as int;
            let x=l.queue.take(k);let y=r.queue.take(k);
            assert(x =~= l.expected.take(k));
            assert(y =~= r.expected.take(k));
            if k==4 {
                assert(x==seq![0u8,0u8,0u8,32u8] && x==y);
            }
            if k==36 {assert(x =~= l.expected);assert(y =~= r.expected);}
        }
    }
}

pub type Chronicle=Seq<(Move,Seq<View>)>;
pub type Policy=spec_fn(Seq<View>,Chronicle)->Option<Move>;
pub open spec fn scheduled(xs:Seq<Reader>,past:Chronicle,p:Policy,fuel:nat)->Option<Chronicle>
    decreases fuel,
{
    if fuel==0 {Some(past)} else {
        match p(views(xs),past) {
            None=>Some(past),
            Some(e)=>{
                let j=e.address as int;
                if j>=xs.len() || !allowed(xs[j],e.input) {None} else {
                    let ys=xs.update(j,next(xs[j],command(xs[j],e.input)));
                    scheduled(ys,past.push((e,views(ys))),p,(fuel-1) as nat)
                }
            },
        }
    }
}
// The scheduler may adapt across all addresses, and its fixed coins can be
// arbitrarily correlated across turns. Each arm uses its own digest bytes.
pub proof fn coupled(l:Seq<Reader>,r:Seq<Reader>,past:Chronicle,p:Policy,fuel:nat)
    requires views(l)==views(r),
        forall|i:int| 0<=i<l.len() ==> honest(#[trigger] l[i]),
        forall|i:int| 0<=i<r.len() ==> honest(#[trigger] r[i]),
    ensures scheduled(l,past,p,fuel)==scheduled(r,past,p,fuel), decreases fuel,
{
    assert(views(l).len()==l.len() && views(r).len()==r.len());
    if fuel>0 {
        if let Some(e)=p(views(l),past) {
            let j=e.address as int;
            if j<l.len() {
                assert(views(l)[j]==view(l[j]));
                assert(views(r)[j]==view(r[j]));
                assert(views(l)[j]==views(r)[j]);
                same_step(l[j],r[j],e.input);
                if allowed(l[j],e.input) {
                    let x=l.update(j,next(l[j],command(l[j],e.input)));
                    let y=r.update(j,next(r[j],command(r[j],e.input)));
                    assert(views(x) =~= views(y)) by {
                        assert forall|i:int| 0<=i<x.len() implies views(x)[i]==views(y)[i] by {
                            assert(views(l)[i]==view(l[i]) && views(r)[i]==view(r[i]));
                            assert(views(l)[i]==views(r)[i]);
                            assert(views(x)[i]==view(x[i]) && views(y)[i]==view(y[i]));
                        }
                    }
                    assert forall|i:int| 0<=i<x.len() implies honest(#[trigger] x[i]) by {
                        if i!=j {assert(l[i]==x[i]);} else {assert(honest(x[j]));}
                    }
                    assert forall|i:int| 0<=i<y.len() implies honest(#[trigger] y[i]) by {
                        if i!=j {assert(r[i]==y[i]);} else {assert(honest(y[j]));}
                    }
                    coupled(x,y,past.push((e,views(x))),p,(fuel-1) as nat);
                }
            }
        }
    }
}

// Evaluate both controllers on the common stopped prefix. Their coins and
// external inputs may differ. Charge only the first reached choice difference.
pub open spec fn first_difference(xs:Seq<Reader>,past:Chronicle,l:Policy,r:Policy,fuel:nat)->bool
    decreases fuel,
{
    if fuel==0 {false}
    else if l(views(xs),past)!=r(views(xs),past) {true}
    else {
        match l(views(xs),past) {
            None=>false,
            Some(e)=>{
                let j=e.address as int;
                if j>=xs.len() || !allowed(xs[j],e.input) {false} else {
                    let ys=xs.update(j,next(xs[j],command(xs[j],e.input)));
                    first_difference(ys,past.push((e,views(ys))),l,r,(fuel-1) as nat)
                }
            },
        }
    }
}
proof fn common_prefix(xs:Seq<Reader>,past:Chronicle,l:Policy,r:Policy,fuel:nat)
    requires !first_difference(xs,past,l,r,fuel),
    ensures scheduled(xs,past,l,fuel)==scheduled(xs,past,r,fuel),decreases fuel,
{
    if fuel>0 {
        if let Some(e)=l(views(xs),past) {
            let j=e.address as int;
            if j<xs.len() && allowed(xs[j],e.input) {
                let ys=xs.update(j,next(xs[j],command(xs[j],e.input)));
                common_prefix(ys,past.push((e,views(ys))),l,r,(fuel-1) as nat);
            }
        }
    }
}
pub struct Pair {
    pub left:Seq<Reader>, pub right:Seq<Reader>, pub left_policy:Policy, pub right_policy:Policy,
}
pub open spec fn admitted(x:Pair)->bool {
    &&& views(x.left)==views(x.right)
    &&& forall|i:int| 0<=i<x.left.len() ==> honest(#[trigger] x.left[i])
    &&& forall|i:int| 0<=i<x.right.len() ==> honest(#[trigger] x.right[i])
}
// With the two prescribed marginal laws on a common ticket space, division
// by the total ticket mass gives the stopped receipt-test probability bound.
pub proof fn population(xs:Seq<Pair>,m:law::Mass<Pair>,fuel:nat,test:spec_fn(Option<Chronicle>)->bool)
    requires forall|i:int| 0<=i<xs.len() ==> admitted(#[trigger] xs[i]),
    ensures ({
        let left=|x:Pair|test(scheduled(x.left,seq![],x.left_policy,fuel));
        let right=|x:Pair|test(scheduled(x.right,seq![],x.right_policy,fuel));
        let bad=|x:Pair|first_difference(x.left,seq![],x.left_policy,x.right_policy,fuel);
        let a=law::votes(xs,m,left);let b=law::votes(xs,m,right);let c=law::votes(xs,m,bad);
        a<=b+c && b<=a+c
    }),decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let x=xs.last();
        assert forall|i:int| 0<=i<p.len() implies admitted(#[trigger] p[i]) by {assert(xs[i]==p[i]);}
        population(p,m,fuel,test);
        let left=|x:Pair|test(scheduled(x.left,seq![],x.left_policy,fuel));
        let right=|x:Pair|test(scheduled(x.right,seq![],x.right_policy,fuel));
        let bad=|x:Pair|first_difference(x.left,seq![],x.left_policy,x.right_policy,fuel);
        if !bad(x) {
            assert(admitted(x));
            common_prefix(x.left,seq![],x.left_policy,x.right_policy,fuel);
            coupled(x.left,x.right,seq![],x.right_policy,fuel);
        }
        law::step(xs,m,left);law::step(xs,m,right);law::step(xs,m,bad);
    }
}

pub open spec fn cut(s:Reader)->rc::Cut {
    rc::Cut{queued:s.queue,expected:s.expected,low:s.read.len(),high:s.read.len(),
            returned:Some(s.phase is Returned)}
}
pub open spec fn status(s:Reader)->rc::Status {
    match s.phase {
        Phase::Returned(true)=>rc::Status::Confirmed,
        Phase::Returned(false)=>rc::Status::Refused,
        _=>rc::Status::Pending,
    }
}
pub proof fn label(s:Reader)
    requires valid(s), ensures rc::resolved(cut(s)),rc::resolved_status(cut(s))==status(s),
{
    if s.read.len()==36 {assert(s.read==s.queue.take(36));}
}
pub open spec fn waiting(expected:Seq<u8>)->Reader {
    Reader{expected,queue:expected.take(35),read:expected.take(35),target:36,
           closed:false,phase:Phase::Reading}
}
pub proof fn reach_wait(expected:Seq<u8>)
    requires expected.len()==36 && expected.take(4)==seq![0u8,0u8,0u8,32u8],
    ensures valid(waiting(expected)), ({
        let a=initial(expected);let hdr=Op::Forward(expected.take(4));
        let b=next(a,hdr);let c=next(b,Op::Data(4));
        let prefix=Op::Forward(expected.subrange(4,35));let d=next(c,prefix);
        &&& enabled(a,hdr) && enabled(b,Op::Data(4)) && enabled(c,prefix) && enabled(d,Op::Data(31))
        &&& next(d,Op::Data(31))==waiting(expected)
    }),
{
    let h=expected.take(4);let q=h+expected.subrange(4,35);
    assert(Seq::<u8>::empty()+h =~= h);
    assert(h.take(4) =~= h);
    assert(body(h)==32);
    assert(q =~= expected.take(35));
    assert(q.take(35) =~= q);
}
pub open spec fn tail_ops(last:Option<u8>)->(Op,Op) {
    match last {Some(b)=>(Op::Forward(seq![b]),Op::Data(1)),None=>(Op::HalfClose,Op::Eof)}
}
pub open spec fn suffix(id:nat,last:Option<u8>)->Seq<Event> {
    let (a,b)=tail_ops(last);
    seq![Event{address:id,op:a},Event{address:id,op:b},Event{address:id,op:Op::Return}]
}
pub open spec fn finished(expected:Seq<u8>,last:Option<u8>)->Reader {
    let (a,b)=tail_ops(last);next(next(next(waiting(expected),a),b),Op::Return)
}
proof fn append_step(start:Seq<Reader>,p:Seq<Event>,s:Seq<Reader>,e:Event)
    requires replay(start,p)==Some(s),e.address<s.len(),enabled(s[e.address as int],e.op),
    ensures replay(start,p.push(e))==Some(s.update(e.address as int,next(s[e.address as int],e.op))),
{
    assert(p.push(e).drop_last() =~= p);
}
// The other lanes retain their exact reader state through these three events.
pub proof fn finish_at(start:Seq<Reader>,p:Seq<Event>,s:Seq<Reader>,id:nat,last:Option<u8>,expected:Seq<u8>)
    requires replay(start,p)==Some(s),id<s.len(),s[id as int]==waiting(expected),
        expected.len()==36 && expected.take(4)==seq![0u8,0u8,0u8,32u8],
    ensures replay(start,p+suffix(id,last))==Some(s.update(id as int,finished(expected,last))),
        status(finished(expected,last))==(if last==Some(expected[35]) {rc::Status::Confirmed}else{rc::Status::Refused}),
{
    reach_wait(expected);
    let j=id as int;let ops=suffix(id,last);let a=ops[0];let b=ops[1];let c=ops[2];
    let x=next(s[j],a.op);let y=next(x,b.op);
    if let Some(byte)=last {
        let q=expected.take(35)+seq![byte];
        assert(q.take(36) =~= q);
        if byte==expected[35] {assert(q =~= expected);} else {assert(q[35]!=expected[35]);}
    }
    append_step(start,p,s,a);
    let sx=s.update(j,x);let sy=sx.update(j,y);
    append_step(start,p.push(a),sx,b);
    append_step(start,p.push(a).push(b),sy,c);
    assert(p+ops =~= p.push(a).push(b).push(c));
    assert(sy.update(j,next(y,c.op)) =~= s.update(j,finished(expected,last)));
}

pub proof fn stopped_group<T>(v:T,start:Seq<Reader>,events:Seq<Event>,rs:Seq<Seq<rc::Status>>,
    l:rc::Fine<T>,f:spec_fn(rc::Atom<T>)->bool)
    requires forall|i:int| 0<=i<start.len() ==> valid(#[trigger] start[i]),
    ensures replay(start,events) matches Some(s) ==> {
        let cs=Seq::new(s.len(),|i:int|cut(s[i]));
        let labels=Seq::new(s.len(),|i:int|status(s[i]));
        let (a,b)=rc::sides(rc::group(v,rs),l,|_:rc::Atom<T>|true);
        &&& rc::feasible(cs,labels)
        &&& rc::group_cost(v,cs,rs,l,f)==law::surplus(a-b)
    },
{
    addressed(start,events);
    if let Some(s)=replay(start,events) {
        let cs=Seq::new(s.len(),|i:int|cut(s[i]));
        let labels=Seq::new(s.len(),|i:int|status(s[i]));
        assert forall|i:int| 0<=i<s.len() implies rc::resolved(#[trigger] cs[i]) by {label(s[i]);}
        assert forall|i:int| 0<=i<s.len() implies rc::possible(cs[i],#[trigger] labels[i]) by {
            label(s[i]);rc::unique_status(cs[i],labels[i]);
        }
        rc::resolved_group(v,cs,rs,l,f);
    }
}

pub open spec fn statuses(s:Seq<Reader>)->Seq<rc::Status> {
    Seq::new(s.len(),|i:int|status(s[i]))
}
pub open spec fn certified<T>(v:T,start:Seq<Reader>,p:Seq<Event>,labels:Seq<rc::Status>,
    rs:Seq<Seq<rc::Status>>,l:rc::Fine<T>,f:spec_fn(rc::Atom<T>)->bool) -> bool {
    match replay(start,p) {
        None=>false,
        Some(s)=>{
            let cs=Seq::new(s.len(),|i:int|cut(s[i]));
            let (a,b)=rc::sides(rc::group(v,rs),l,|_:rc::Atom<T>|true);
            statuses(s)==labels && rc::feasible(cs,labels)
                && rc::group_cost(v,cs,rs,l,f)==law::surplus(a-b)
        },
    }
}

}
