use vstd::prelude::*;
use crate::traffic;
verus! {

pub struct Label { pub session:nat, pub to_service:bool }
pub struct Context { pub key:Seq<u8>, pub nonce:u64, pub ad:Seq<u8> }
pub enum Action {
    Seal{plain:Seq<u8>,cipher:Seq<u8>},
    Open{cipher:Seq<u8>,answer:Option<Seq<u8>>},
    Expose,
}
pub struct Event {pub label:Label,pub ctx:Context,pub action:Action}
pub open spec fn first(key:Seq<u8>)->Context {Context{key,nonce:0,ad:Seq::empty()}}
pub trait OtherDomain {
    spec fn seal_other(ctx:Context,plain:Seq<u8>)->Seq<u8>;
    spec fn open_other(ctx:Context,cipher:Seq<u8>)->Option<Seq<u8>>;
}
pub open spec fn encrypt<M:OtherDomain>(ctx:Context,plain:Seq<u8>)->Seq<u8> {
    if ctx==first(ctx.key) {traffic::seal(ctx.key,plain)} else {M::seal_other(ctx,plain)}
}
pub open spec fn decrypt<M:OtherDomain>(ctx:Context,cipher:Seq<u8>)->Option<Seq<u8>> {
    if ctx==first(ctx.key) {traffic::open(ctx.key,cipher)} else {M::open_other(ctx,cipher)}
}
pub open spec fn genuine<M:OtherDomain>(e:Event)->bool {
    e.ctx.key.len()==32 && match e.action {
        Action::Seal{plain,cipher}=>encrypt::<M>(e.ctx,plain)==cipher,
        Action::Open{cipher,answer}=>decrypt::<M>(e.ctx,cipher)==answer,
        Action::Expose=>true,
    }
}
pub open spec fn valid<M:OtherDomain>(h:Seq<Event>)->bool {
    forall|i:int| 0<=i<h.len() ==> #[trigger] genuine::<M>(h[i])
}
pub open spec fn accepted_first(e:Event)->bool {
    e.ctx==first(e.ctx.key) && e.ctx.key.len()==32 && match e.action {
        Action::Open{cipher,answer}=>answer is Some && traffic::open(e.ctx.key,cipher)==answer,
        _=>false,
    }
}
pub open spec fn prior_seal(h:Seq<Event>,e:Event,i:int)->bool {
    &&& 0<=i<h.len() && h[i].ctx==e.ctx && h[i].action is Seal && e.action is Open
    &&& h[i].action->Seal_cipher==e.action->Open_cipher
}
pub open spec fn fresh(h:Seq<Event>,e:Event)->bool {
    !(exists|i:int| #[trigger] prior_seal(h,e,i))
}
pub proof fn source_or_fresh<M:OtherDomain>(h:Seq<Event>,e:Event)
    requires valid::<M>(h),accepted_first(e),
    ensures fresh(h,e) || exists|i:int| #[trigger] prior_seal(h,e,i)
        && e.action->Open_answer==Some(h[i].action->Seal_plain),
{
    if !fresh(h,e) {
        let i=choose|i:int| #[trigger] prior_seal(h,e,i);
        assert(genuine::<M>(h[i]));
        traffic::first_packet(e.ctx.key,h[i].action->Seal_plain);
    }
}

// Project only input actions, preserving global occurrence and direction.
// The per-key oracle recomputes replies; neither reply field is an input.
pub enum Request { Seal(Seq<u8>), Open(Seq<u8>), Expose }
pub struct Query {pub at:int,pub label:Label,pub nonce:u64,pub ad:Seq<u8>,pub request:Request}
pub open spec fn ask(at:int,e:Event)->Query {
    Query{at,label:e.label,nonce:e.ctx.nonce,ad:e.ctx.ad,request:match e.action {
        Action::Seal{plain,cipher}=>Request::Seal(plain),
        Action::Open{cipher,answer}=>Request::Open(cipher),Action::Expose=>Request::Expose}}
}
pub open spec fn project(h:Seq<Event>,key:Seq<u8>)->Seq<Query> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let old=project(h.drop_last(),key);let e=h.last();
        if e.ctx.key==key {old.push(ask(h.len()-1,e))} else {old}
    }
}
pub struct Return {pub at:int,pub label:Label,pub nonce:u64,pub ad:Seq<u8>,pub plain:Seq<u8>,pub cipher:Seq<u8>}
pub open spec fn output(q:Query,p:Seq<u8>,c:Seq<u8>)->Return {
    Return{at:q.at,label:q.label,nonce:q.nonce,ad:q.ad,plain:p,cipher:c}
}
pub open spec fn emitted(h:Seq<Event>,key:Seq<u8>)->Seq<Return> decreases h.len() {
    if h.len()==0 {Seq::empty()} else {
        let s=emitted(h.drop_last(),key);let e=h.last();
        if e.ctx.key==key && e.action is Seal {
            s.push(output(ask(h.len()-1,e),e.action->Seal_plain,e.action->Seal_cipher))
        } else {s}
    }
}
pub open spec fn disclosed(h:Seq<Event>,key:Seq<u8>)->bool {
    exists|i:int| 0<=i<h.len() && #[trigger] h[i].ctx.key==key && h[i].action is Expose
}
pub open spec fn same(r:Return,q:Query,cipher:Seq<u8>)->bool {
    r.nonce==q.nonce && r.ad==q.ad && r.cipher==cipher
}
pub open spec fn seen(table:Seq<Return>,q:Query,cipher:Seq<u8>)->bool {
    exists|j:int| 0<=j<table.len() && #[trigger] same(table[j],q,cipher)
}
pub open spec fn used_nonce(table:Seq<Return>,nonce:u64)->bool {
    exists|i:int| 0<=i<table.len() && #[trigger] table[i].nonce==nonce
}

pub struct Meter {pub seals:nat,pub opens:nat,pub exposures:nat}
pub open spec fn empty_cost()->Meter {Meter{seals:0,opens:0,exposures:0}}
pub open spec fn increment(m:Meter,r:Request)->Meter {
    Meter {seals:m.seals+if r is Seal {1nat} else {0nat},
           opens:m.opens+if r is Open {1nat} else {0nat},
           exposures:m.exposures+if r is Expose {1nat} else {0nat}}
}
pub open spec fn cost(qs:Seq<Query>)->Meter decreases qs.len() {
    if qs.len()==0 {empty_cost()} else {increment(cost(qs.drop_last()),qs.last().request)}
}
/// Counts directly over the global source prefix, including rejected openings.
pub open spec fn source_cost(h:Seq<Event>,key:Seq<u8>)->Meter decreases h.len() {
    if h.len()==0 {empty_cost()} else {
        let m=source_cost(h.drop_last(),key);let e=h.last();
        if e.ctx.key!=key {m} else {
            Meter{seals:m.seals+if e.action is Seal {1nat} else {0nat},
                  opens:m.opens+if e.action is Open {1nat} else {0nat},
                  exposures:m.exposures+if e.action is Expose {1nat} else {0nat}}
        }
    }
}
pub open spec fn within(m:Meter,cap:Meter)->bool {m.seals<=cap.seals && m.opens<=cap.opens && m.exposures<=cap.exposures}

pub struct Game {
    pub table:Seq<Return>, pub exposed:bool, pub repeated_nonce:bool,
    pub last:Option<Option<Seq<u8>>>,pub last_win:bool,pub first_win:Option<int>,
}
pub open spec fn empty()->Game {
    Game{table:Seq::empty(),exposed:false,repeated_nonce:false,last:None,last_win:false,first_win:None}
}
pub open spec fn advance<M:OtherDomain>(key:Seq<u8>,s:Game,q:Query)->Game {
    let ctx=Context{key,nonce:q.nonce,ad:q.ad};
    match q.request {
        Request::Seal(p)=>Game{table:s.table.push(output(q,p,encrypt::<M>(ctx,p))),exposed:s.exposed,
            repeated_nonce:s.repeated_nonce || used_nonce(s.table,q.nonce),
            last:None,last_win:false,first_win:s.first_win},
        Request::Open(c)=>{
            let answer=decrypt::<M>(ctx,c);
            let win=answer is Some && !s.exposed && !seen(s.table,q,c);
            Game{table:s.table,exposed:s.exposed,repeated_nonce:s.repeated_nonce,last:Some(answer),last_win:win,
                first_win:if win && s.first_win is None {Some(q.at)} else {s.first_win}}
        },
        Request::Expose=>Game{table:s.table,exposed:true,repeated_nonce:s.repeated_nonce,
            last:None,last_win:false,first_win:s.first_win}
    }
}
pub open spec fn replay<M:OtherDomain>(key:Seq<u8>,qs:Seq<Query>)->Game decreases qs.len() {
    if qs.len()==0 {empty()} else {advance::<M>(key,replay::<M>(key,qs.drop_last()),qs.last())}
}
/// The verifier-only integrity experiment refuses the first over-budget request.
pub open spec fn capped<M:OtherDomain>(key:Seq<u8>,qs:Seq<Query>,cap:Meter)->Option<Game> decreases qs.len() {
    if qs.len()==0 {Some(empty())} else {
        match capped::<M>(key,qs.drop_last(),cap) {
            None=>None,Some(s)=>if within(cost(qs),cap) {Some(advance::<M>(key,s,qs.last()))} else {None},
        }
    }
}
pub proof fn budget<M:OtherDomain>(key:Seq<u8>,qs:Seq<Query>,cap:Meter)
    ensures capped::<M>(key,qs,cap)==if within(cost(qs),cap) {Some(replay::<M>(key,qs))} else {None},
        cost(qs).seals+cost(qs).opens+cost(qs).exposures==qs.len(),
    decreases qs.len(),
{
    if qs.len()>0 {budget::<M>(key,qs.drop_last(),cap);}
}
proof fn push_disclosed(h:Seq<Event>,e:Event,key:Seq<u8>)
    ensures disclosed(h.push(e),key) <==> disclosed(h,key) || (e.ctx.key==key && e.action is Expose),
{
    assert(h.push(e)[h.len() as int]==e);
    if e.ctx.key==key && e.action is Expose {assert(h.push(e)[h.len() as int].ctx.key==key);}
    if disclosed(h.push(e),key) {
        let i=choose|i:int| 0<=i<h.len()+1 && #[trigger] h.push(e)[i].ctx.key==key && h.push(e)[i].action is Expose;
        if i<h.len() {assert(h[i]==h.push(e)[i]);}
    }
    if disclosed(h,key) {
        let i=choose|i:int| 0<=i<h.len() && #[trigger] h[i].ctx.key==key && h[i].action is Expose;
        assert(h.push(e)[i]==h[i]);
    }
}
pub proof fn projection<M:OtherDomain>(h:Seq<Event>,key:Seq<u8>)
    requires valid::<M>(h),
    ensures replay::<M>(key,project(h,key)).table==emitted(h,key),
        replay::<M>(key,project(h,key)).exposed==disclosed(h,key),
        cost(project(h,key))==source_cost(h,key),
    decreases h.len(),
{
    if h.len()>0 {
        let before=h.drop_last();let e=h.last();assert(before.push(e) =~= h);
        assert forall|i:int| 0<=i<before.len() implies #[trigger] genuine::<M>(before[i]) by {assert(before[i]==h[i]);}
        projection::<M>(before,key);push_disclosed(before,e,key);
        let qs=project(before,key);let q=ask(before.len() as int,e);
        assert(qs.push(q).drop_last() =~= qs);assert(genuine::<M>(e));
    }
}
proof fn output_match(h:Seq<Event>,e:Event)
    requires e.action is Open,
    ensures seen(emitted(h,e.ctx.key),ask(h.len() as int,e),e.action->Open_cipher) <==> !fresh(h,e),
    decreases h.len(),
{
    let key=e.ctx.key;let c=e.action->Open_cipher;let q=ask(h.len() as int,e);let tbl=emitted(h,key);
    if h.len()>0 {
        let before=h.drop_last();let z=h.last();let old=emitted(before,key);
        output_match(before,e);
        if seen(tbl,q,c) {
            let j=choose|j:int| 0<=j<tbl.len() && #[trigger] same(tbl[j],q,c);
            if j<old.len() {
                assert(old[j]==tbl[j]);assert(same(old[j],ask(before.len() as int,e),c));
                let i=choose|i:int| #[trigger] prior_seal(before,e,i);
                assert(before[i]==h[i]);assert(prior_seal(h,e,i));
            } else {assert(prior_seal(h,e,h.len()-1));}
        }
        if !fresh(h,e) {
            let i=choose|i:int| #[trigger] prior_seal(h,e,i);
            if i<before.len() {
                assert(before[i]==h[i]);assert(prior_seal(before,e,i));
                let j=choose|j:int| 0<=j<old.len() && #[trigger] same(old[j],ask(before.len() as int,e),c);
                assert(tbl[j]==old[j]);assert(same(tbl[j],q,c));
            } else {assert(same(tbl[tbl.len()-1],q,c));}
        }
    }
}
// Both directions of the ordinal correspondence are useful: identical
// operations from separate sessions remain distinct even with the same key.
pub proof fn query_at(h:Seq<Event>,key:Seq<u8>,i:int)
    requires 0<=i<h.len(),h[i].ctx.key==key,
    ensures ({let n=project(h.take(i),key).len() as int;0<=n<project(h,key).len()
        && project(h,key)[n]==ask(i,h[i])}),
    decreases h.len()-i,
{
    let a=h.drop_last();
    if i<a.len() {assert(a[i]==h[i]);query_at(a,key,i);assert(a.take(i) =~= h.take(i));}
    else {assert(h.take(i) =~= a);}
}
pub proof fn query_origin(h:Seq<Event>,key:Seq<u8>,n:int)
    requires 0<=n<project(h,key).len(),
    ensures ({let q=project(h,key)[n]; 0<=q.at<h.len() && h[q.at].ctx.key==key && q==ask(q.at,h[q.at])
        && project(h.take(q.at),key).len()==n}),
    decreases h.len(),
{
    let a=h.drop_last();let old=project(a,key);
    if n<old.len() {
        query_origin(a,key,n);let j=old[n].at;assert(a[j]==h[j]);assert(a.take(j) =~= h.take(j));
    } else {assert(h.take(h.len()-1) =~= a);}
}
pub proof fn query_prefix(h:Seq<Event>,key:Seq<u8>,n:int)
    requires 0<=n<=h.len(),
    ensures project(h.take(n),key).len()<=project(h,key).len()
        && project(h,key).take(project(h.take(n),key).len() as int)==project(h.take(n),key),
    decreases h.len()-n,
{
    let qs=project(h.take(n),key);
    if n==h.len() {assert(h.take(n) =~= h);assert(qs.take(qs.len() as int) =~= qs);}
    else {
        let a=h.drop_last();query_prefix(a,key,n);assert(a.take(n) =~= h.take(n));
        if h.last().ctx.key==key {
            assert(project(a,key).push(ask(h.len()-1,h.last())).take(qs.len() as int) =~= qs);
        }
    }
}
pub proof fn return_at(h:Seq<Event>,key:Seq<u8>,i:int)
    requires 0<=i<h.len(),h[i].ctx.key==key,h[i].action is Seal,
    ensures ({let n=emitted(h.take(i),key).len() as int;let z=h[i];
        0<=n<emitted(h,key).len() && emitted(h,key)[n]==output(ask(i,z),z.action->Seal_plain,z.action->Seal_cipher)}),
    decreases h.len()-i,
{
    let a=h.drop_last();
    if i<a.len() {assert(a[i]==h[i]);return_at(a,key,i);assert(a.take(i) =~= h.take(i));}
    else {assert(h.take(i) =~= a);}
}
pub proof fn return_origin(h:Seq<Event>,key:Seq<u8>,n:int)
    requires 0<=n<emitted(h,key).len(),
    ensures ({let r=emitted(h,key)[n];let z=h[r.at];0<=r.at<h.len() && z.ctx.key==key && z.action is Seal
        && r==output(ask(r.at,z),z.action->Seal_plain,z.action->Seal_cipher)
        && emitted(h.take(r.at),key).len()==n}),
    decreases h.len(),
{
    let a=h.drop_last();let old=emitted(a,key);
    if n<old.len() {
        return_origin(a,key,n);let j=old[n].at;assert(a[j]==h[j]);assert(a.take(j) =~= h.take(j));
    } else {assert(h.take(h.len()-1) =~= a);}
}
pub open spec fn encryption_nonce(h:Seq<Event>,key:Seq<u8>,nonce:u64,i:int)->bool {
    0<=i<h.len() && h[i].ctx.key==key && h[i].action is Seal && h[i].ctx.nonce==nonce
}
pub open spec fn reused_nonce(h:Seq<Event>,key:Seq<u8>)->bool {
    exists|i:int,j:int| 0<=i<j<h.len() && #[trigger] encryption_nonce(h,key,h[j].ctx.nonce,i)
        && #[trigger] encryption_nonce(h,key,h[j].ctx.nonce,j)
}
proof fn repeat_step(h:Seq<Event>,e:Event,key:Seq<u8>)
    ensures reused_nonce(h.push(e),key) <==> (reused_nonce(h,key) ||
        (e.ctx.key==key && e.action is Seal && used_nonce(emitted(h,key),e.ctx.nonce))),
{
    let t=h.push(e);let table=emitted(h,key);let last=h.len() as int;
    assert(t[last]==e);
    if reused_nonce(t,key) {
        let (i,j)=choose|i:int,j:int| 0<=i<j<t.len() && #[trigger] encryption_nonce(t,key,t[j].ctx.nonce,i)
            && #[trigger] encryption_nonce(t,key,t[j].ctx.nonce,j);
        assert(h[i]==t[i]);
        if j<last {
            assert(h[j]==t[j]);assert(encryption_nonce(h,key,h[j].ctx.nonce,i));assert(encryption_nonce(h,key,h[j].ctx.nonce,j));
        } else {
            return_at(h,key,i);let n=emitted(h.take(i),key).len() as int;assert(table[n].nonce==e.ctx.nonce);
        }
    }
    if reused_nonce(h,key) {
        let (i,j)=choose|i:int,j:int| 0<=i<j<h.len() && #[trigger] encryption_nonce(h,key,h[j].ctx.nonce,i)
            && #[trigger] encryption_nonce(h,key,h[j].ctx.nonce,j);
        assert(t[i]==h[i] && t[j]==h[j]);assert(encryption_nonce(t,key,t[j].ctx.nonce,i));assert(encryption_nonce(t,key,t[j].ctx.nonce,j));
    }
    if e.ctx.key==key && e.action is Seal && used_nonce(table,e.ctx.nonce) {
        let n=choose|n:int| 0<=n<table.len() && #[trigger] table[n].nonce==e.ctx.nonce;
        return_origin(h,key,n);let i=table[n].at;assert(t[i]==h[i]);
        assert(encryption_nonce(t,key,t[last].ctx.nonce,i));assert(encryption_nonce(t,key,t[last].ctx.nonce,last));
    }
}
pub proof fn nonce_accounting<M:OtherDomain>(h:Seq<Event>,key:Seq<u8>)
    requires valid::<M>(h),
    ensures replay::<M>(key,project(h,key)).repeated_nonce==reused_nonce(h,key),
    decreases h.len(),
{
    if h.len()>0 {
        let a=h.drop_last();let e=h.last();assert(a.push(e) =~= h);
        assert forall|i:int| 0<=i<a.len() implies #[trigger] genuine::<M>(a[i]) by {assert(a[i]==h[i]);}
        nonce_accounting::<M>(a,key);projection::<M>(a,key);repeat_step(a,e,key);
        let qs=project(a,key);let q=ask(a.len() as int,e);assert(qs.push(q).drop_last() =~= qs);
    }
}

pub open spec fn through(h:Seq<Event>,e:Event)->Seq<Query> {
    project(h,e.ctx.key).push(ask(h.len() as int,e))
}
pub proof fn reduce_fresh<M:OtherDomain>(h:Seq<Event>,e:Event,cap:Meter)
    requires valid::<M>(h),accepted_first(e),fresh(h,e),within(cost(through(h,e)),cap),
    ensures ({
        let key=e.ctx.key;let qs=through(h,e);let s=capped::<M>(key,qs,cap)->Some_0;
        &&& capped::<M>(key,qs,cap) is Some && qs==project(h.push(e),key)
        &&& qs.last()==ask(h.len() as int,e) && cost(qs)==increment(source_cost(h,key),qs.last().request)
        &&& cost(qs).seals+cost(qs).opens+cost(qs).exposures==qs.len()
        &&& s.last==Some(e.action->Open_answer) && s.table==emitted(h,key)
        &&& s.repeated_nonce==reused_nonce(h,key)
        &&& s.exposed==disclosed(h,key) && (s.last_win <==> !disclosed(h,key))
        &&& s.first_win==if !disclosed(h,key) && replay::<M>(key,project(h,key)).first_win is None {
            Some(h.len() as int)
        } else {replay::<M>(key,project(h,key)).first_win}
        &&& !disclosed(h,key) ==> s.first_win is Some
    }),
{
    let key=e.ctx.key;let prev=project(h,key);let qs=through(h,e);
    assert(qs.drop_last() =~= prev);assert(h.push(e).drop_last() =~= h);
    projection::<M>(h,key);nonce_accounting::<M>(h,key);output_match(h,e);budget::<M>(key,qs,cap);
}

}
