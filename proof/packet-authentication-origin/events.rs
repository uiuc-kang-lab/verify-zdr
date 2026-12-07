use vstd::prelude::*;

verus! {

// A faithful value representation must preserve equality within each game
// type, including the two opaque key_t slots. These are ghost values.
pub struct Fields {
    pub static_key: Seq<u8>, pub prologue: Seq<u8>,
    pub ei: Seq<u8>, pub payload1: Seq<u8>, pub payload1_enc: Seq<u8>,
    pub er: Seq<u8>, pub payload2: Seq<u8>, pub payload2_enc: Seq<u8>,
    pub t1: Seq<u8>, pub t2: Seq<u8>, pub counter: u64,
    pub ciphertext: Seq<u8>, pub plaintext: Seq<u8>,
}

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Site { SendI, SendR, ReceiveR, ReceiveI, Receipt }
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Query { InitiatorReceives, ResponderReceives, Receipt }
pub struct Event { pub site: Site, pub fields: Fields, pub receipt: Option<Seq<u8>> }

pub open spec fn antecedent(q:Query,e:Event)->bool {
    match q { Query::InitiatorReceives=>e.site==Site::ReceiveI, Query::ResponderReceives=>e.site==Site::ReceiveR,
              Query::Receipt=>e.site==Site::Receipt }
}
pub open spec fn sender(q:Query,e:Event)->bool {
    if q==Query::ResponderReceives {e.site==Site::SendI} else {e.site==Site::SendR}
}
pub open spec fn receipt_ok(q:Query,e:Event,frame_digest:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    q!=Query::Receipt || e.receipt==Some(frame_digest(e.fields.ciphertext))
}
pub open spec fn matches(q:Query, e:Event, f:Fields, receive:bool)->bool {
    e.fields==f && (if receive {antecedent(q,e)} else {sender(q,e)})
}
pub open spec fn number(q:Query, es:Seq<Event>, f:Fields, receive:bool)->nat decreases es.len() {
    if es.len()==0 {0} else { number(q,es.drop_last(),f,receive) + if matches(q,es.last(),f,receive) {1nat} else {0nat} }
}

// The observed receipt variable is part of the receipt query's quantified
// antecedent. receipt_ok enforces one value per field tuple on a good run.
pub open spec fn counts(q:Query,es:Seq<Event>,frame_digest:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    forall|i:int| 0<=i<es.len() && antecedent(q,#[trigger] es[i]) ==>
        receipt_ok(q,es[i],frame_digest)
        && number(q,es,es[i].fields,true)<=number(q,es,es[i].fields,false)
}
pub open spec fn same_at(q:Query,es:Seq<Event>,i:int,j:int,frame_digest:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    &&& 0<=i<es.len() && 0<=j<es.len() && antecedent(q,es[i]) && sender(q,es[j])
    &&& es[i].fields==es[j].fields && receipt_ok(q,es[i],frame_digest)
}
pub open spec fn match_at(q:Query,es:Seq<Event>,i:int,j:int,frame_digest:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    same_at(q,es,i,j,frame_digest) && j<i
}
pub open spec fn prefix_counts(q:Query,es:Seq<Event>,fd:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    forall|k:int| 0<k<=es.len() ==> #[trigger] counts(q,es.take(k),fd)
}
pub open spec fn good(q:Query,es:Seq<Event>,w:spec_fn(int)->int,fd:spec_fn(Seq<u8>)->Seq<u8>)->bool {
    &&& forall|i:int| 0<=i<es.len() && antecedent(q,#[trigger] es[i]) ==> match_at(q,es,i,w(i),fd)
    &&& forall|i:int,k:int| 0<=i<k<es.len() && antecedent(q,#[trigger] es[i]) && antecedent(q,#[trigger] es[k]) ==> w(i)!=w(k)
}

// Zero-based rank among preceding events of the given type and tuple.
pub open spec fn rank(q:Query,es:Seq<Event>,i:int,receive:bool)->nat {
    number(q,es.take(i),es[i].fields,receive)
}
pub open spec fn select(q:Query,es:Seq<Event>,f:Fields,n:nat)->int decreases es.len() {
    if es.len()==0 {-1} else if matches(q,es.last(),f,false) && number(q,es.drop_last(),f,false)==n {
        es.len()-1
    } else {select(q,es.drop_last(),f,n)}
}
pub open spec fn numbered(q:Query,es:Seq<Event>)->spec_fn(int)->int {
    |i:int| select(q,es,es[i].fields,rank(q,es,i,true))
}

proof fn entry(q:Query,es:Seq<Event>,i:int,receive:bool)
    requires 0<=i<es.len(),matches(q,es[i],es[i].fields,receive),
    ensures rank(q,es,i,receive)<number(q,es,es[i].fields,receive),
    decreases es.len(),
{
    if i<es.len()-1 {
        let s=es.drop_last();
        assert(s[i]==es[i]); assert(s.take(i) =~= es.take(i));
        entry(q,s,i,receive);
    } else {assert(es.take(i) =~= es.drop_last()); assert(es[i]==es.last());}
}

proof fn selected(q:Query,es:Seq<Event>,f:Fields,n:nat)
    requires n<number(q,es,f,false),
    ensures ({let j=select(q,es,f,n);0<=j<es.len() && matches(q,es[j],f,false) && rank(q,es,j,false)==n}),
    decreases es.len(),
{
    let s=es.drop_last();
    if matches(q,es.last(),f,false) && number(q,s,f,false)==n {
        assert(es.take(es.len()-1) =~= s);
    } else {
        selected(q,s,f,n);
        let j=select(q,s,f,n);
        assert(s[j]==es[j]); assert(s.take(j) =~= es.take(j));
    }
}

pub proof fn whole(q:Query,es:Seq<Event>,i:int,fd:spec_fn(Seq<u8>)->Seq<u8>) -> (j:int)
    requires counts(q,es,fd), 0<=i<es.len(), antecedent(q,es[i]),
    ensures same_at(q,es,i,j,fd), j==numbered(q,es)(i), rank(q,es,j,false)==rank(q,es,i,true),
{
    entry(q,es,i,true);
    selected(q,es,es[i].fields,rank(q,es,i,true));
    numbered(q,es)(i)
}

proof fn prefix_unique(q:Query,es:Seq<Event>,j:int,k:int,receive:bool)
    requires 0<=j<k<es.len(),matches(q,es[j],es[k].fields,receive),
    ensures rank(q,es,j,receive)<rank(q,es,k,receive),
{
    let s=es.take(k); assert(s[j]==es[j]); assert(s.take(j) =~= es.take(j));
    entry(q,s,j,receive);
}

pub proof fn causal(q:Query,es:Seq<Event>,fd:spec_fn(Seq<u8>)->Seq<u8>)
    requires prefix_counts(q,es,fd),
    ensures good(q,es,numbered(q,es),fd),
{
    let w=numbered(q,es);
    assert forall|i:int| 0<=i<es.len() && antecedent(q,#[trigger] es[i]) implies match_at(q,es,i,w(i),fd) by {
        let s=es.take(i+1); assert(s[i]==es[i]); assert(s.take(i) =~= es.take(i));
        let j=whole(q,s,i,fd); assert(s[j]==es[j]); assert(s.take(j) =~= es.take(j));
        let all=es.take(es.len() as int); assert(counts(q,all,fd)); assert(all =~= es);
        let k=whole(q,es,i,fd);
        if j<k {prefix_unique(q,es,j,k,false);} else if k<j {prefix_unique(q,es,k,j,false);}
        assert(k==j && j<i);
    }
    assert forall|i:int,k:int| 0<=i<k<es.len() && antecedent(q,#[trigger] es[i]) && antecedent(q,#[trigger] es[k])
        implies w(i)!=w(k) by {
        if w(i)==w(k) {
            let all=es.take(es.len() as int); assert(counts(q,all,fd)); assert(all =~= es);
            whole(q,es,i,fd); whole(q,es,k,fd);
            prefix_unique(q,es,i,k,true);
        }
    }
}

pub proof fn earlier(q:Query,es:Seq<Event>,i:int,w:spec_fn(int)->int,fd:spec_fn(Seq<u8>)->Seq<u8>)
    requires good(q,es,w,fd), 0<=i<es.len(), antecedent(q,es[i]),
    ensures match_at(q,es,i,w(i),fd),
{}
}
