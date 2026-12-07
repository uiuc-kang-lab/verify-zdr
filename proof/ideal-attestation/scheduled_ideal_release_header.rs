// @frame
verus! {
pub open spec fn header_has(prefix:Seq<u8>,n:usize)->bool{n<=u32::MAX && prefix==offer::word_bytes(n as u32)}
impl FrameWrite {
    pub(crate) fn completed_response_header(&self)->(out:Option<usize>)
        requires self.valid(),
        ensures out.is_some()==(self.phase()==Phase::Response && self.cursor()==4 && self.state()==WriteStatus::Pending),
            out matches Some(n) ==> 26<=n<=61466 && self.wire().len()==n+4 && header_has(self.prefix(),n),
    {
        if !matches!(self.phase,Phase::Response) || self.sent!=4 || !matches!(self.status(),WriteStatus::Pending){return None;}
        let n=self.bytes.len()-4;
        assert(self.wire().skip(4).len()==n);
        assert(self.prefix() =~= offer::word_bytes(n as u32));
        Some(n)
    }
}
}
// @lane
verus! {
impl Lane {
    pub(crate) fn completed_response_header(&self)->(out:Option<usize>)
        requires self.valid(),
        ensures out.is_some()==(self.stage()==Stage::Writing(Phase::Response) && self.prefix().len()==4),
            out matches Some(n) ==> 26<=n<=61466 && self.writer_wire().len()==n+4 && frame::header_has(self.prefix(),n),
    {
        if let State::Write(p,w)=&self.state {proof{w.bounds();} w.completed_response_header()}else{None}
    }
}
}
// @scheduler
verus! {
// Constructed exclusively by a positive write crossing the response header.
pub struct ReleasedHeader{context:usize,n:usize}
impl ReleasedHeader{
    pub closed spec fn epoch(&self)->usize{self.context}
    pub closed spec fn ciphertext_size(&self)->usize{self.n}
    pub open spec fn valid(&self)->bool{26<=self.ciphertext_size()<=61466}
    pub fn open(self)->(out:(usize,usize)) ensures out==(self.epoch(),self.ciphertext_size()), { (self.context,self.n) }
}
impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    fn current_response_header(&self,id:usize)->(out:Option<usize>)
        requires self.valid(),
        ensures out.is_some()==(self.position(Side::Server,id)==Position::Application(Stage::Writing(application_frame::Phase::Response))
                && self.prefix(Side::Server,id).len()==4),
            out matches Some(n) ==> 26<=n<=61466 && self.writer_wire(Side::Server,id).len()==n+4
                && application_frame::header_has(self.prefix(Side::Server,id),n),
    {
        if id>=self.services.seats.len(){return None;}
        assert(self.services.seats@[id as int].fits(Side::Server,id));
        match &self.services.seats[id]{Seat::Application(l)=>l.completed_response_header(),_=>None}
    }
    pub fn write_with_header(&mut self,id:usize,delivery:Transfer<usize>)->(val:(Outcome,Option<ReleasedHeader>))
        requires old(self).valid(),
        ensures final(self).valid(),final(self).enrollment()==old(self).enrollment(),final(self).preserves_peers(old(self),Side::Server,id),
            val.1.is_some()==((val.0 matches Outcome::Bytes(b) && b.len()>0)
                && final(self).position(Side::Server,id)==Position::Application(Stage::Writing(application_frame::Phase::Response))
                && final(self).prefix(Side::Server,id).len()==4),
            val.1 matches Some(h) ==> h.valid() && h.epoch()==id
                && old(self).prefix(Side::Server,id).len()<4 && final(self).prefix(Side::Server,id).len()==4
                && application_frame::header_has(final(self).prefix(Side::Server,id),h.ciphertext_size())
                && final(self).writer_wire(Side::Server,id).len()==h.ciphertext_size()+4
                && (val.0 matches Outcome::Bytes(b) && final(self).prefix(Side::Server,id)==old(self).prefix(Side::Server,id)+b@),
    {
        let out=self.step(Side::Server,id,Event::Write(delivery));
        if let Outcome::Bytes(b)=&out {
            if b.len()>0 {
                if let Some(n)=self.current_response_header(id) {return (out,Some(ReleasedHeader{context:id,n}));}
            }
        }
        (out,None)
    }
}
}
