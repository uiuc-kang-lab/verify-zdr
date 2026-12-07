// Appended to the original demand module, preserving the same Lane and advance operation.
verus! {
#[derive(Copy,Clone)]
pub enum ReadNotice {
    Issue(Read,usize,usize), // original ticket, current offset, physical demand
    Return(Read,usize,usize,Step),           // distinguish a zero-byte EOF from interruption and error
}
pub trait CountListener {
    spec fn notices(&self)->Seq<ReadNotice>;
    fn notice(&mut self,n:ReadNotice)
        ensures final(self).notices()==old(self).notices().push(n);
}
pub open spec fn returned_step(r:RawRow)->Step{
    match r {RawRow::Bytes(b)=>Step::Progress(b.len()),RawRow::Eof=>Step::Progress(0),
             RawRow::Interrupted=>Step::Interrupted,RawRow::Failed=>Step::Failed}
}
pub open spec fn notice_suffix(o:Observation)->Seq<ReadNotice>{
    match o {Observation::Raw(k,cut,n,r)=>seq![ReadNotice::Issue(k,cut,n),ReadNotice::Return(k,cut,n,returned_step(r))],
             _=>seq![]}
}
impl<S:Raw> Lane<S>{
    // The listener receives the prospective issue even if the stream never returns.
    pub fn monitored_receive<L:CountListener>(&mut self,listener:&mut L)->(o:Observation)
        requires old(self).valid(),
        ensures effect(old(self),final(self),Action::Receive,o),
            final(listener).notices()==old(listener).notices()+notice_suffix(o),
            o is Idle || o is Raw,
    {
        let stop=core::cmp::min(self.body.len()+4-self.key.offset,self.key.budget);
        if self.done || self.faulted || self.prefix.len()==stop {
            let o=self.advance(Action::Receive);
            assert(o is Idle);
            return o;
        }
        let k=self.key;
        let cut=k.offset+self.prefix.len();
        let ask=stop-self.prefix.len();
        listener.notice(ReadNotice::Issue(k,cut,ask));
        let o=self.advance(Action::Receive);
        match &o {
            Observation::Raw(_,_,_,r)=>{
                let step=match r {RawRow::Bytes(b)=>Step::Progress(b.len()),RawRow::Eof=>Step::Progress(0),
                    RawRow::Interrupted=>Step::Interrupted,RawRow::Failed=>Step::Failed};
                listener.notice(ReadNotice::Return(k,cut,ask,step));
                assert(listener.notices() =~= old(listener).notices()+notice_suffix(o));
            },
            _=>{assert(false);},
        }
        o
    }
}
// A returned positive count can describe both matching and mismatching public payloads.
pub proof fn byte_free(k:Read,cut:usize,n:usize,left:Vec<u8>,right:Vec<u8>)
    requires left.len()==right.len(),
    ensures notice_suffix(Observation::Raw(k,cut,n,RawRow::Bytes(left)))
        ==notice_suffix(Observation::Raw(k,cut,n,RawRow::Bytes(right))),
{}
}
