// Translation of completed public observations into the existing stopped watcher.
pub mod lifetime_observer {
use super::*;
use stopped_public_observer::{cut, step, Cut, Item, PublicRule, Rule, Watch};
verus! {

pub enum Milestone { DecoderReset, WorkspaceDrop, CloseAttempt, CloseReturn, OwnerAction, WorkerReturn, Park }

// A cookie names a logical established connection for this observation, independently of fd reuse.
// E is the entire recorded public annotation (bytes, timing, errors etc.) at this interface.
pub enum Public<E> {
    Read { connection: u64, requested: u64, result: i64, annotation: E },
    Other(E),
}
pub enum Record<E> { Local(Milestone), Observed(Public<E>) }

pub open spec fn is_eof<E>(cookie: u64, event: Public<E>) -> bool {
    match event {
        Public::Read { connection, requested, result, .. } =>
            connection == cookie && requested > 0 && result == 0,
        Public::Other(_) => false,
    }
}

pub open spec fn item<E>(cookie: u64, event: Public<E>) -> Item<Public<E>> {
    Item { token: event, terminal: is_eof(cookie, event) }
}

pub open spec fn project<E>(cookie: u64, trace: Seq<Record<E>>) -> Seq<Item<Public<E>>>
    decreases trace.len(),
{
    if trace.len() == 0 { Seq::empty() } else {
        let before = project(cookie, trace.drop_last());
        match trace.last() {
            Record::Local(_) => before,
            Record::Observed(e) => before.push(item(cookie, e)),
        }
    }
}

pub open spec fn refined<K,E>(cookie: u64, seed: K, rule: Rule<K,Public<E>>,
    trace: Seq<Record<E>>) -> Cut<Public<E>>
{
    cut(seed, rule, project(cookie, trace))
}

pub proof fn push_record<E>(cookie: u64, t: Seq<Record<E>>, r: Record<E>)
    ensures project(cookie,t.push(r)) == match r {
        Record::Local(_) => project(cookie,t),
        Record::Observed(e) => project(cookie,t).push(item(cookie,e)),
    },
{
    assert(t.push(r).drop_last() =~= t);
}

pub proof fn extend<K,E>(cookie: u64, seed: K, rule: Rule<K,Public<E>>,
    t: Seq<Record<E>>, r: Record<E>)
    ensures refined(cookie,seed,rule,t.push(r)) == match r {
        Record::Local(_) => refined(cookie,seed,rule,t),
        Record::Observed(e) => step(seed,rule,refined(cookie,seed,rule,t),item(cookie,e)),
    },
{
    push_record(cookie,t,r);
    if let Record::Observed(e) = r {
        let old = project(cookie,t);
        assert(old.push(item(cookie,e)).drop_last() =~= old);
    }
}

pub proof fn append<E>(cookie: u64, a: Seq<Record<E>>, b: Seq<Record<E>>)
    ensures project(cookie,a+b) == project(cookie,a) + project(cookie,b),
    decreases b.len(),
{
    if b.len() == 0 { assert(a+b =~= a); }
    else {
        let p = b.drop_last();
        append(cookie,a,p);
        assert(p.push(b.last()) =~= b);
        assert((a+p).push(b.last()) =~= a+b);
        push_record(cookie,a+p,b.last());
        push_record(cookie,p,b.last());
        if let Record::Observed(e) = b.last() {
            let x=project(cookie,a); let y=project(cookie,p); let z=item(cookie,e);
            assert((x+y).push(z) =~= x+y.push(z));
        }
    }
}

pub proof fn invisible_cleanup<K,E>(cookie:u64,seed:K,rule:Rule<K,Public<E>>,
    before:Seq<Record<E>>, after:Seq<Record<E>>, m:Milestone)
    ensures refined(cookie,seed,rule,before.push(Record::Local(m))+after)
             == refined(cookie,seed,rule,before+after),
{
    append(cookie,before.push(Record::Local(m)),after);
    append(cookie,before,after);
    push_record(cookie,before,Record::Local(m));
}

// This applies to the concrete worker cleanups with any public prefix and suffix.
pub proof fn local_only<E>(cookie:u64, t:Seq<Record<E>>)
    requires forall|j:int| 0<=j<t.len() ==> (#[trigger] t[j]) is Local,
    ensures project(cookie,t).len()==0,
    decreases t.len(),
{
    if t.len()>0 {
        let p=t.drop_last();
        assert forall|j:int| 0<=j<p.len() implies (#[trigger] p[j]) is Local by {
            assert(p[j]==t[j]);
        }
        local_only(cookie,p);
        assert(t[t.len()-1] is Local);
    }
}

pub proof fn cleanup_interval<K,E>(cookie:u64,seed:K,rule:Rule<K,Public<E>>,
    before:Seq<Record<E>>, middle:Seq<Record<E>>, after:Seq<Record<E>>)
    requires forall|j:int| 0<=j<middle.len() ==> (#[trigger] middle[j]) is Local,
    ensures refined(cookie,seed,rule,before+middle+after)==refined(cookie,seed,rule,before+after),
{
    local_only(cookie,middle);
    append(cookie,before,middle);
    append(cookie,before+middle,after);
    append(cookie,before,after);
    assert(project(cookie,before+middle) =~= project(cookie,before));
}

// A positive terminal result has an actual source witness in the input trace.
pub proof fn origin<E>(cookie:u64,t:Seq<Record<E>>,i:int)
    requires 0<=i<project(cookie,t).len(),
    ensures exists|j:int| 0<=j<t.len() &&
        (#[trigger] t[j]) == Record::Observed(project(cookie,t)[i].token)
        && project(cookie,t)[i].terminal == is_eof(cookie,project(cookie,t)[i].token),
    decreases t.len(),
{
    let p=t.drop_last();let xs=project(cookie,p);
    if i<xs.len() {
        origin(cookie,p,i);
        let j=choose|j:int| 0<=j<p.len() &&
            (#[trigger] p[j]) == Record::Observed(xs[i].token)
            && xs[i].terminal == is_eof(cookie,xs[i].token);
        assert(t[j]==p[j]);
    } else {
        assert(t[t.len()-1]==t.last());
    }
}

pub proof fn terminal_witness<K,E>(cookie:u64,seed:K,rule:Rule<K,Public<E>>,t:Seq<Record<E>>)
    requires refined(cookie,seed,rule,t).terminal,
    ensures exists|j:int| 0<=j<t.len() &&
        (#[trigger] t[j])==Record::Observed(refined(cookie,seed,rule,t).seen.last().token)
        && is_eof(cookie,refined(cookie,seed,rule,t).seen.last().token),
{
    let xs=project(cookie,t); let c=refined(cookie,seed,rule,t);
    stopped_public_observer::shape(seed,rule,xs);
    let i=c.seen.len()-1;
    assert(c.seen.last()==xs[i]);
    origin(cookie,t,i);
}

pub fn observe<K,E,R:PublicRule<K,Public<E>>>(cookie:u64, w:&mut Watch<K,Public<E>,R>,
    record:Record<E>)
    ensures final(w).key()==old(w).key(), final(w).policy()==old(w).policy(),
        final(w).view()==match record {
            Record::Local(_) => old(w).view(),
            Record::Observed(e) => step(old(w).key(),old(w).policy(),old(w).view(),item(cookie,e)),
        },
{
    if let Record::Observed(e) = record {
        let terminal = match &e {
            Public::Read { connection,requested,result,.. } =>
                *connection==cookie && *requested>0 && *result==0,
            Public::Other(_) => false,
        };
        w.observe(Item {token:e,terminal});
    }
}

pub struct Limit;
impl<E> PublicRule<usize,Public<E>> for Limit {
    open spec fn test(&self,limit:usize,seen:Seq<Item<Public<E>>>) -> bool { seen.len()>=limit }
    fn decide(&self,limit:&usize,seen:&[Item<Public<E>>]) -> (answer:bool) {
        seen.len()>=*limit
    }
}
pub fn run<K,E,R:PublicRule<K,Public<E>>>(cookie:u64,seed:K,rule:R,
    trace:Vec<Record<E>>) -> (w:Watch<K,Public<E>,R>)
    ensures w.key()==seed, w.policy()==(|s:K,h:Seq<Item<Public<E>>>|rule.test(s,h)),
        w.view()==refined(cookie,seed,w.policy(),trace@),
{
    let mut w=Watch::new(seed,rule);
    let count=trace.len();
    let ghost records=trace@;
    // Reverse once so pop consumes the original order and moves arbitrary owned E.
    let mut input=trace;
    let mut stack:Vec<Record<E>>=Vec::new();
    while input.len()>0
        invariant input@==records.take(input.len() as int), input.len()+stack.len()==count,
            count==records.len(),
            forall|j:int| 0<=j<stack.len() ==> #[trigger] stack@[j] == records[count-1-j],
        decreases input.len(),
    {
        let ghost v=input@;
        let r=input.pop().unwrap();
        assert(input@ =~= records.take(input.len() as int));
        assert(r==records[count-1-stack.len()]);
        stack.push(r);
    }
    let mut i:usize=0;
    assert(records.take(0) =~= Seq::empty());
    while stack.len()>0
        invariant i+stack.len()==count, records.len()==count,
            forall|j:int| 0<=j<stack.len() ==> #[trigger] stack@[j] == records[count-1-j],
            w.key()==seed, w.policy()==(|s:K,h:Seq<Item<Public<E>>>|rule.test(s,h)),
            w.view()==refined(cookie,seed,w.policy(),records.take(i as int)),
        decreases stack.len(),
    {
        let ghost s=stack@;
        let r=stack.pop().unwrap();
        proof {
            assert(r==s[s.len()-1]);
            assert(r==records[i as int]);
            assert(records.take(i as int).push(r) =~= records.take(i+1));
            extend(cookie,seed,w.policy(),records.take(i as int),r);
        }
        observe(cookie,&mut w,r);
        i+=1;
    }
    assert(records.take(i as int) =~= records);
    w
}
}
}
