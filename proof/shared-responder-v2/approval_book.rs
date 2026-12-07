//! Public Noise parameters taken from reached Context replies. Evidence can
//! differ between authenticated documents for the same handshake parameters.
use confined_boundary::{policy,same_digest};
use query_driver::Input;
use wire_origin::{Answer,Log,Payload};
use vstd::prelude::*;

verus! {
pub const PARAMETERS:usize=172;
pub struct Origin {pub at:nat,pub context:usize,pub nonce:[u8;32],pub parameters:Seq<u8>}
pub open spec fn append(log:Log)->Option<Origin> {
    let (at,arg,a)=log.last();
    match (at.channel,arg,a) {
        (Input::Context,Payload::Issue(_,nonce),Answer::Ready(w))=>Some(Origin{
            at:(log.len()-1) as nat,context:at.context,nonce,parameters:w@.take(PARAMETERS as int),
        }),
        _=>None,
    }
}
pub open spec fn offers(log:Log)->Seq<Origin> decreases log.len() {
    if log.len()==0 {Seq::empty()} else {
        let prev=offers(log.drop_last());
        match append(log) {Some(row)=>prev.push(row),None=>prev}
    }
}
pub proof fn step(log:Log)
    requires log.len()>0,
    ensures offers(log)==match append(log) {Some(row)=>offers(log.drop_last()).push(row),None=>offers(log.drop_last())},
{}

pub open spec fn issued(log:Log,row:Origin)->bool {
    &&& row.at<log.len()
    &&& log[row.at as int].0.channel==Input::Context && log[row.at as int].0.context==row.context
    &&& log[row.at as int].1 matches Payload::Issue(_,ch) && ch==row.nonce
    &&& log[row.at as int].2 matches Answer::Ready(b) && b@.take(PARAMETERS as int)==row.parameters
}
pub proof fn source(log:Log,i:int)
    requires 0<=i<offers(log).len(), ensures issued(log,offers(log)[i]),
    decreases log.len(),
{
    if log.len()>0 {
        let before=log.drop_last();step(log);
        if i<offers(before).len(){
            source(before,i);
            let row=offers(before)[i];
            assert(offers(log)[i]==row);
            assert(log[row.at as int]==before[row.at as int]);
        }else{assert(offers(log)[i]==append(log).unwrap());}
    }
}
pub proof fn size(log:Log)
    ensures offers(log).len()<=query_driver::calls(wire_origin::charged(log),Input::Context),
    decreases log.len(),
{
    if log.len()>0 {
        let before=log.drop_last();let at=log.last().0;
        size(before);step(log);
        assert(wire_origin::charged(log) =~= wire_origin::charged(before).push(at));
        query_driver::submitted_count(wire_origin::charged(before),at,Input::Context);
    }
}

pub struct Stamp {ctx:usize,nonce:[u8;32],parameters:[u8;172],at:Ghost<nat>}
impl Stamp {
    pub closed spec fn row(&self)->Origin {Origin{at:self.at@,context:self.ctx,nonce:self.nonce,parameters:self.parameters@}}
    pub fn new(id:usize,nonce:[u8;32],body:&[u8],at:Ghost<nat>)->(s:Self)
        requires body.len()>=PARAMETERS,
        ensures s.row()==(Origin{at:at@,context:id,nonce,parameters:body@.take(PARAMETERS as int)}),
    {
        let mut parameters=[0;172];
        parameters.copy_from_slice(&body[..PARAMETERS]);
        Stamp{ctx:id,nonce,parameters,at}
    }
    pub fn context(&self)->(n:usize) ensures n==self.row().context, {self.ctx}
}
pub open spec fn rows(xs:Seq<Stamp>)->Seq<Origin>{xs.map(|_,s:Stamp|s.row())}
pub open spec fn agrees(row:Origin,nonce:[u8;32],body:Seq<u8>)->bool {
    row.nonce@==nonce@ && row.parameters==body.take(PARAMETERS as int)
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Pick { Missing,One(usize),Ambiguous }
pub open spec fn found(s:Seq<Origin>,nonce:[u8;32],body:Seq<u8>,i:int)->bool {
    0<=i<s.len() && agrees(s[i],nonce,body)
}
pub open spec fn exact(s:Seq<Origin>,nonce:[u8;32],body:Seq<u8>,p:Pick)->bool {
    match p {
        Pick::Missing=>forall|i:int| !#[trigger] found(s,nonce,body,i),
        Pick::One(n)=>found(s,nonce,body,n as int) && forall|i:int| #[trigger] found(s,nonce,body,i) ==> i==n,
        Pick::Ambiguous=>exists|i:int,j:int| i<j && #[trigger] found(s,nonce,body,i) && #[trigger] found(s,nonce,body,j),
    }
}
pub fn locate(table:&[Stamp],nonce:&[u8;32],body:&[u8])->(p:Pick)
    requires body.len()>=PARAMETERS, ensures exact(rows(table@),*nonce,body@,p),
{
    let mut p=Pick::Missing;
    let mut i=0;
    let ghost s=rows(table@);
    while i<table.len()
        invariant body.len()>=PARAMETERS,!(p is Ambiguous),i<=table.len(),exact(s.take(i as int),*nonce,body@,p),s==rows(table@),
        decreases table.len()-i,
    {
        let t=&table[i];
        let matches=same_digest(&t.nonce,nonce) && policy::same_bytes(&t.parameters,&body[..PARAMETERS]);
        proof {
            assert(t.row()==s[i as int]);
            assert(matches==agrees(s[i as int],*nonce,body@));
            assert forall|j:int| 0<=j<i implies
                found(s.take(i as int),*nonce,body@,j)==found(s.take(i+1),*nonce,body@,j) by {
                assert(s.take(i as int)[j]==s.take(i+1)[j]);
            }
        }
        let ghost next=s.take(i+1);
        assert(next[i as int]==s[i as int]);
        assert(found(next,*nonce,body@,i as int)==matches);
        if matches {
            if let Pick::One(old)=p {
                proof {
                    assert(old<i);
                    assert(found(s,*nonce,body@,old as int));
                    assert(found(s,*nonce,body@,i as int));
                    assert(exists|a:int,b:int| a<b && #[trigger] found(s,*nonce,body@,a) && #[trigger] found(s,*nonce,body@,b));
                }
                return Pick::Ambiguous;
            }
            p=Pick::One(i);
        }
        proof {
            match p {
                Pick::Missing=>{assert forall|j:int| !#[trigger] found(next,*nonce,body@,j) by {
                    if 0<=j<i {assert(!found(s.take(i as int),*nonce,body@,j));}
                }},
                Pick::One(n)=>{
                    if n<i {assert(found(s.take(i as int),*nonce,body@,n as int));}
                    assert(found(next,*nonce,body@,n as int));
                    assert forall|j:int| #[trigger] found(next,*nonce,body@,j) implies j==n by {
                        if j<i {assert(found(s.take(i as int),*nonce,body@,j));}
                    }
                },
                _=>{},
            }
        }
        i+=1;
    }
    assert(s.take(i as int) =~= s);
    p
}
}
