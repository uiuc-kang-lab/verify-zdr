use vstd::prelude::*;
use crate::blind::Candidate;

verus! {
pub struct Query {pub nonce:nat,pub ad:Seq<u8>,pub plaintext:Seq<u8>}
pub enum Command { Halt(bool), Encrypt(Query), Open(Candidate) }
pub enum Reply { Cipher(Seq<u8>,nat), Plain(Seq<u8>), Bottom }
pub struct Record { pub input:Query, pub output:Candidate }
pub struct Check { pub seen:Option<Record>,pub candidate:Candidate }
pub type History=Seq<Reply>;
pub type Policy=spec_fn(History)->Command;
pub type Stream=spec_fn(Query)->Seq<u8>;
pub type Tag=spec_fn(nat,Seq<u8>,Seq<u8>)->nat;
pub type After=spec_fn(History,Candidate)->bool;

pub open spec fn issued(q:Query,stream:Stream,tag:Tag)->Record {
    let text=stream(q);
    Record{input:q,output:Candidate{nonce:q.nonce,ad:q.ad,text,tag:Some(tag(q.nonce,q.ad,text))}}
}
pub open spec fn returned(r:Record)->Reply { Reply::Cipher(r.output.text,r.output.tag.unwrap()) }
pub open spec fn valid(c:Candidate,tag:Tag)->bool {
    c.tag==Some(tag(c.nonce,c.ad,c.text))
}
// The original table lookup includes the complete ciphertext (including tag), AD and nonce.
pub open spec fn replay(seen:Option<Record>,c:Candidate)->bool {
    seen.is_some() && seen.unwrap().output==c
}
pub open spec fn path(p:Policy,k:Stream,t:Tag,h:History,seen:Option<Record>,q:nat,steps:nat)
    ->Seq<Check> decreases steps {
    if steps==0 {Seq::empty()} else {match p(h) {
        Command::Halt(_)=>Seq::empty(),
        Command::Encrypt(x)=>if seen.is_some() {Seq::empty()} else {
            let r=issued(x,k,t);path(p,k,t,h.push(returned(r)),Some(r),q,(steps-1) as nat)
        },
        Command::Open(c)=>if q==0 {Seq::empty()} else if replay(seen,c) {
            path(p,k,t,h.push(Reply::Plain(seen.unwrap().input.plaintext)),seen,(q-1) as nat,(steps-1) as nat)
        } else {
            seq![Check{seen,candidate:c}]+path(p,k,t,h.push(Reply::Bottom),seen,(q-1) as nat,(steps-1) as nat)
        },
    }}
}
pub open spec fn vote(p:Policy,k:Stream,t:Tag,h:History,seen:Option<Record>,q:nat,steps:nat,
    ordinary:bool,after:After)->bool decreases steps {
    if steps==0 {false} else {match p(h) {
        Command::Halt(v)=>v,
        Command::Encrypt(x)=>if seen.is_some() {false} else {
            let r=issued(x,k,t);vote(p,k,t,h.push(returned(r)),Some(r),q,(steps-1) as nat,ordinary,after)
        },
        Command::Open(c)=>if q==0 {false} else if replay(seen,c) {
            vote(p,k,t,h.push(Reply::Plain(seen.unwrap().input.plaintext)),seen,(q-1) as nat,(steps-1) as nat,ordinary,after)
        } else if ordinary && valid(c,t) {after(h,c)} else {
            vote(p,k,t,h.push(Reply::Bottom),seen,(q-1) as nat,(steps-1) as nat,ordinary,after)
        },
    }}
}
pub proof fn first_novel(p:Policy,k:Stream,t:Tag,h:History,seen:Option<Record>,q:nat,steps:nat,after:After)
    ensures ({
        let a=path(p,k,t,h,seen,q,steps);
        a.len()<=q && (vote(p,k,t,h,seen,q,steps,true,after)!=vote(p,k,t,h,seen,q,steps,false,after) ==>
             exists|i:int| 0<=i<a.len() && valid(#[trigger] a[i].candidate,t) && !replay(a[i].seen,a[i].candidate))
    }), decreases steps {
    if steps>0 {match p(h) {
      Command::Halt(_)=>{},
      Command::Encrypt(x)=>if seen.is_none() {
          let r=issued(x,k,t);first_novel(p,k,t,h.push(returned(r)),Some(r),q,(steps-1) as nat,after);
      },
      Command::Open(c)=>if q>0 {
          if replay(seen,c) {
              first_novel(p,k,t,h.push(Reply::Plain(seen.unwrap().input.plaintext)),seen,(q-1) as nat,(steps-1) as nat,after);
          } else {
              let h2=h.push(Reply::Bottom);let q2=(q-1) as nat;let n=(steps-1) as nat;
              first_novel(p,k,t,h2,seen,q2,n,after);
              let a=path(p,k,t,h,seen,q,steps);let tail=path(p,k,t,h2,seen,q2,n);
              if valid(c,t) { assert(a[0].candidate==c && a[0].seen==seen); }
              else if vote(p,k,t,h,seen,q,steps,true,after)!=vote(p,k,t,h,seen,q,steps,false,after) {
                  let i=choose|i:int| 0<=i<tail.len() && valid(#[trigger] tail[i].candidate,t) && !replay(tail[i].seen,tail[i].candidate);
                  assert(a[i+1].candidate==tail[i].candidate && a[i+1].seen==tail[i].seen);
              }
          }
      },
    }}
}
// All pre-encryption choices on the reference path are independent of the tag oracle.
// After a single issuance, equal returned tags for that actual input suffice.
pub proof fn after_one(p:Policy,k:Stream,t:Tag,u:Tag,h:History,seen:Record,q:nat,n:nat)
    ensures path(p,k,t,h,Some(seen),q,n)==path(p,k,u,h,Some(seen),q,n),decreases n {
    if n>0 {if let Command::Open(c)=p(h) {if q>0 {
        let reply=if replay(Some(seen),c) { Reply::Plain(seen.input.plaintext) } else {Reply::Bottom};
        after_one(p,k,t,u,h.push(reply),seen,(q-1) as nat,(n-1) as nat);
    }}}
}
pub open spec fn first_encryption(p:Policy,h:History,q:nat,n:nat)->Option<Query> decreases n {
    if n==0 {None} else {match p(h) {
        Command::Halt(_)=>None,Command::Encrypt(x)=>Some(x),
        Command::Open(_)=>if q==0 {None} else {first_encryption(p,h.push(Reply::Bottom),(q-1) as nat,(n-1) as nat)},
    }}
}
pub proof fn one_public_tag(p:Policy,k:Stream,t:Tag,u:Tag,h:History,q:nat,n:nat)
    requires first_encryption(p,h,q,n).is_some() ==> ({
        let x=first_encryption(p,h,q,n).unwrap();t(x.nonce,x.ad,k(x))==u(x.nonce,x.ad,k(x))
    }),
    ensures path(p,k,t,h,None,q,n)==path(p,k,u,h,None,q,n),decreases n {
    if n>0 {match p(h) {
       Command::Halt(_)=>{},
       Command::Encrypt(x)=>{let r=issued(x,k,t);assert(r==issued(x,k,u));
           after_one(p,k,t,u,h.push(returned(r)),r,q,(n-1) as nat);},
       Command::Open(_)=>if q>0 {one_public_tag(p,k,t,u,h.push(Reply::Bottom),(q-1) as nat,(n-1) as nat);},
    }}
}

pub open spec fn before(p:Policy,h:History,q:nat,n:nat)->Seq<Candidate> decreases n {
    if n==0 {Seq::empty()} else {match p(h) {
        Command::Open(c)=>if q==0 {Seq::empty()} else {seq![c]+before(p,h.push(Reply::Bottom),(q-1) as nat,(n-1) as nat)},
        _=>Seq::empty(),
    }}
}
proof fn remembers(p:Policy,k:Stream,t:Tag,h:History,r:Record,q:nat,n:nat)
    ensures forall|i:int| 0<=i<path(p,k,t,h,Some(r),q,n).len() ==>
        (#[trigger] path(p,k,t,h,Some(r),q,n)[i]).seen==Some(r),decreases n {
    if n>0 {if let Command::Open(c)=p(h) {if q>0 {
        let reply=if replay(Some(r),c) {Reply::Plain(r.input.plaintext)} else {Reply::Bottom};
        remembers(p,k,t,h.push(reply),r,(q-1) as nat,(n-1) as nat);
        let a=path(p,k,t,h,Some(r),q,n);let b=path(p,k,t,h.push(reply),Some(r),(q-1) as nat,(n-1) as nat);
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i]).seen==Some(r) by {
            if !replay(Some(r),c) && i>0 {assert(a[i]==b[i-1]);}
        }
    }}}
}
pub proof fn split_exposure(p:Policy,k:Stream,t:Tag,h:History,q:nat,n:nat)
    ensures ({
        let a=path(p,k,t,h,None,q,n);let b=before(p,h,q,n);
        b.len()<=a.len()<=q &&
        (forall|i:int| 0<=i<b.len() ==> (#[trigger] a[i]).seen.is_none() && a[i].candidate==b[i]) &&
        (forall|i:int| b.len()<=i<a.len() ==> (#[trigger] a[i]).seen.is_some())
    }),decreases n {
    first_novel(p,k,t,h,None,q,n,|_,_|false);
    if n>0 {match p(h) {
        Command::Halt(_)=>{},
        Command::Encrypt(x)=>{let r=issued(x,k,t);remembers(p,k,t,h.push(returned(r)),r,q,(n-1) as nat);},
        Command::Open(c)=>if q>0 {
            let hh=h.push(Reply::Bottom);let qq=(q-1) as nat;let nn=(n-1) as nat;
            split_exposure(p,k,t,hh,qq,nn);
            let a=path(p,k,t,h,None,q,n);let b=before(p,h,q,n);
            let aa=path(p,k,t,hh,None,qq,nn);let bb=before(p,hh,qq,nn);
            assert forall|i:int| 0<=i<b.len() implies (#[trigger] a[i]).seen.is_none() && a[i].candidate==b[i] by {
                if i>0 {assert(a[i]==aa[i-1] && b[i]==bb[i-1]);}
            }
            assert forall|i:int| b.len()<=i<a.len() implies (#[trigger] a[i]).seen.is_some() by {
                assert(a[i]==aa[i-1]);
            }
        },
    }}
}
}
