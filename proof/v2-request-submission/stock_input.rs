//! The stock reader runs when the addressed application reads its own private
//! port, after the original connected/model checks. Only the public header is
//! returned to the host. Prompt and request origin are erased evidence.
use super::*;
use crate::stock_cli::{Cut,read_encoded,read_return};
use confined_boundary::prompt::Source;
verus! {
pub struct Read<S:Source> {pub before:Ghost<S>,pub after:Ghost<S>,pub cut:Ghost<Cut>}
impl<S:Source> Read<S>{
    pub open spec fn authored(&self)->bool {
        read_return(self.before@,self.after@,self.cut@) && self.cut@.record().is_some()
    }

}
pub struct Stock<S:Source> {
    input:S,tokens:usize,home:usize,reads:Ghost<Seq<Read<S>>>,answers:Vec<Vec<u8>>,
}
impl<S:Source> Stock<S> {
    pub closed spec fn reads(&self)->Seq<Read<S>> {
        if forall|i:int| 0<=i<self.reads@.len() ==> #[trigger] self.reads@[i].authored() {self.reads@}else{Seq::empty()}
    }
    pub open spec fn entries(&self)->Seq<([u8;8],Seq<u8>)> {
        self.reads().map(|_:int,r:Read<S>|([0u8,0,0,0,0,0,0,0],r.cut@.record().unwrap()))
    }
    pub fn new(input:S,tokens:usize,home:usize)->(s:Self)
        ensures s.reads()==Seq::<Read<S>>::empty(),
    {Self{input,tokens,home,reads:Ghost(Seq::empty()),answers:Vec::new()}}
}
impl<S:Source,H:Checkpoint> PrivatePort<H> for Stock<S> {
    closed spec fn address(&self)->nat {self.home as nat}
    open spec fn submitted(&self)->Seq<([u8;8],Seq<u8>)> {self.entries()}
    closed spec fn delivered(&self)->Seq<Seq<u8>> {self.answers@.map(|_:int,b:Vec<u8>|b@)}
    fn read(&mut self)->(out:Option<Submission>) {
        let ghost start=self.input;
        let (body,Ghost(cut))=read_encoded(&mut self.input,self.tokens);
        let Some(b)=body else{return None;};
        let n=b.len();
        proof {
            let r=Read{before:Ghost(start),after:Ghost(self.input),cut:Ghost(cut)};
            let prior=self.reads();
            self.reads=Ghost(prior.push(r));
            assert forall|i:int| 0<=i<self.reads@.len() implies #[trigger] self.reads@[i].authored() by {
                if i<prior.len() {assert(prior[i]==old(self).reads@[i]);}
            }
            assert(self.reads()==prior.push(r));
            assert(self.entries() =~= old(self).entries().push(([0u8,0,0,0,0,0,0,0],b@)));
        }
        Some(Submission{id:[0u8,0,0,0,0,0,0,0],body:b,buffers:Buffers{record:n+9,encrypted:n+25,incoming:61466,plaintext:61450}})
    }
    fn complete(&mut self,value:PrivateResult<H>) {
        let record=value.record();
        let mut bytes=Vec::new();bytes.extend_from_slice(record);
        assert(bytes@ =~= record@);
        self.answers.push(bytes);
        assert(<Self as PrivatePort<H>>::delivered(self) =~=
            <Self as PrivatePort<H>>::delivered(old(self)).push(value.response().produced().bytes()));
    }
}

pub fn addressed<C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,S:Source>(
    app:&mut Sessions<'_,C,G,R,H,Stock<S>>,socket:usize,
)->(out:(Outcome,Vec<u8>,Ghost<Option<(Order,Read<S>)>>))
    requires old(app).valid(),
    ensures final(app).valid(),out.2@.is_some()==(out.0==Outcome::Published),
        out.2@.is_none() ==> out.1.len()==0,
        out.2@ matches Some((o,r)) ==> ({
            &&& o.valid() && o.socket()==socket && final(app).log()==o.cut()
            &&& read_return(r.before@,r.after@,r.cut@) && r.cut@.record()==Some(o.request().skip(9))
            &&& final(app).seats()[socket as int].port().reads().last()==r
            &&& r.cut@.bytes.len()<=16384 && o.request().len()==17+r.cut@.bytes.len()
            &&& out.1.len()==4 && confined_boundary::offer::word(out.1@,0)==o.ciphertext().len()
            &&& STOCK_HEADER
        }),
{
    let (result,bytes,Ghost(order))=crate::request_cut::submit_and_read(app,socket);
    let ghost origin=match order {
        None=>None,Some(o)=>{
            let p=app.seats()[socket as int].port();
            let r=p.reads().last();
            assert(p.entries().last()==([0u8,0,0,0,0,0,0,0],r.cut@.record().unwrap()));
            assert(p.reads().len()>0);
            assert(p.reads@[p.reads@.len()-1].authored());
            Some((o,r))
        },
    };
    (result,bytes,Ghost(origin))
}
}
