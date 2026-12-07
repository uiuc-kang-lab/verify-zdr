// The original generic retry and frame bodies are inserted below.
// Source Raw contracts account for returned prefixes, including zero and errors.
use vstd::prelude::*;
use confined_boundary::{effects::Error,offer,stream::{Raw,Step}};
#[cfg(verus_keep_ghost)]
use confined_boundary::effects::{extension,frame};

verus! {
pub proof fn trans<T>(a:Seq<T>,b:Seq<T>,c:Seq<T>)
    requires a.is_prefix_of(b),b.is_prefix_of(c),ensures a.is_prefix_of(c),
{assert(a =~= c.take(a.len() as int));}
pub struct Call {pub at:nat,pub demand:nat,pub result:Step,pub accepted:Seq<u8>}
pub open spec fn amount(s:Step)->nat {
    match s {Step::Progress(n)=>n as nat,_=>0}
}
pub open spec fn writes(data:Seq<u8>,base:nat,c:Call)->bool {
    &&& base<=c.at<base+data.len()
    &&& c.demand==base+data.len()-c.at
    &&& c.accepted.len()==amount(c.result)<=c.demand
    &&& c.accepted==data.subrange(c.at-base,c.at-base+c.accepted.len())
}
pub open spec fn piece(data:Seq<u8>,base:nat,calls:Seq<Call>,begin:int)->bool {
    forall|i:int| begin<=i<calls.len() ==> writes(data,base,#[trigger] calls[i])
}
pub open spec fn linked(h:Seq<Call>,initial:nat,end:nat)->bool {
    &&& end==if h.len()==0 {initial} else {h.last().at+h.last().accepted.len()}
    &&& forall|j:int| 0<=j<h.len() ==> #[trigger] h[j].at==if j==0 {initial}
        else {h[j-1].at+h[j-1].accepted.len()}
}
// A prospective issue has a buffer demand and no returned count. Calling
// this lemma at the original slice site never appends a public result.
pub proof fn issue(data:Seq<u8>,off:usize,offered:Seq<u8>,base:nat,observed:Seq<u8>,before:Seq<u8>)
    requires off<data.len(), offered==data.subrange(off as int,data.len() as int),
        base==before.len(),observed==before+data.take(off as int),
    ensures offered.len()>0 && offered.len()+observed.len()==base+data.len(),
        offered==data.skip(off as int),
{}
pub struct Writer<S:Raw>{raw:S,history:Ghost<Seq<Call>>,initial:Ghost<nat>}
impl<S:Raw> Writer<S>{
    pub closed spec fn log(&self)->Seq<Call>{self.history@}
    pub closed spec fn observed(&self)->Seq<u8>{self.raw.observed()}
    pub closed spec fn received(&self)->Seq<u8>{self.raw.received()}
    pub closed spec fn initial(&self)->nat{self.initial@}
    pub open spec fn valid(&self)->bool{linked(self.log(),self.initial(),self.observed().len())}
    pub fn new(raw:S)->(w:Self)
        ensures w.valid(), w.log().len()==0,w.observed()==raw.observed(),w.initial()==raw.observed().len(),
    {Writer{initial:Ghost(raw.observed().len()),raw,history:Ghost(Seq::empty())}}
    fn write_once(&mut self,bytes:&[u8])->(step:Step)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).initial()==old(self).initial(),
            final(self).received()==old(self).received(),
            amount(step)<=bytes.len(),
            final(self).observed()==old(self).observed()+bytes@.take(amount(step) as int),
            final(self).log()==old(self).log().push(Call{at:old(self).observed().len(),demand:bytes@.len(),
                result:step,accepted:bytes@.take(amount(step) as int)}),
    {
        let ghost at=self.observed().len();
        let step=self.raw.write_once(bytes);
        proof {
            assert(bytes@.take(0) =~= Seq::<u8>::empty());
            let c=Call{at,demand:bytes@.len(),result:step,accepted:bytes@.take(amount(step) as int)};
            self.history=Ghost(self.log().push(c));
            assert forall|j:int| 0<=j<self.log().len() implies #[trigger] self.log()[j].at==
                if j==0 {self.initial()} else {self.log()[j-1].at+self.log()[j-1].accepted.len()} by {
                if j<old(self).log().len() {assert(self.log()[j]==old(self).log()[j]);}
                else {assert(self.log()[j]==c);}
            }
        }
        step
    }
    fn write_all(&mut self,bytes:&[u8])->(ok:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).initial()==old(self).initial(),
            old(self).log().is_prefix_of(final(self).log()),
            piece(bytes@,old(self).observed().len(),final(self).log(),old(self).log().len() as int),
            bytes.len()>0 ==> old(self).log().len()<final(self).log().len(),
            final(self).received()==old(self).received(),
            extension(old(self).observed(),final(self).observed(),bytes@),
            ok ==> final(self).observed()==old(self).observed()+bytes@,
    {retry(self,bytes)}
    fn flush(&mut self)->(ok:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).log()==old(self).log(),final(self).initial()==old(self).initial(),
            final(self).observed()==old(self).observed(),final(self).received()==old(self).received(),
    {self.raw.flush_once()}
}

#[verifier::exec_allows_no_decreases_clause]
pub fn retry<S:Raw>(stream:&mut Writer<S>,bytes:&[u8])->(ok:bool)
    requires old(stream).valid(),
    ensures final(stream).valid(),final(stream).initial()==old(stream).initial(),
        old(stream).log().is_prefix_of(final(stream).log()),
        piece(bytes@,old(stream).observed().len(),final(stream).log(),old(stream).log().len() as int),
        bytes.len()>0 ==> old(stream).log().len()<final(stream).log().len(),
        final(stream).received()==old(stream).received(),
        extension(old(stream).observed(),final(stream).observed(),bytes@),
        ok ==> final(stream).observed()==old(stream).observed()+bytes@,
{
// SOURCE_RETRY
}

pub open spec fn framing(data:Seq<u8>,base:nat,c:Call)->bool {
    if c.at<base+4 {writes(offer::word_bytes(data.len() as u32),base,c)}
    else {writes(data,base+4,c)}
}
pub fn framed_write<S:Raw>(io:&mut Writer<S>,bytes:&[u8],maximum:usize)->(result:Result<(),Error>)
    requires old(io).valid(),
    ensures final(io).valid(), final(io).initial()==old(io).initial(),
        old(io).log().is_prefix_of(final(io).log()),
        0<bytes.len()<=maximum && bytes.len()<=u32::MAX ==> old(io).log().len()<final(io).log().len()
            && final(io).log()[old(io).log().len() as int].demand==4,
        forall|i:int| old(io).log().len()<=i<final(io).log().len() ==>
            framing(bytes@,old(io).observed().len(),#[trigger] final(io).log()[i]),
        final(io).received()==old(io).received(),
        extension(old(io).observed(),final(io).observed(),frame(bytes@)),
        result is Ok ==> final(io).observed()==old(io).observed()+frame(bytes@),
{
// SOURCE_FRAME
}
}
