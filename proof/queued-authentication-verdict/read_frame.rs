verus! {
impl FrameRead {
    pub fn body_when_ready(&self)->(body:Option<Vec<u8>>)
        requires self.valid(), ensures body matches Some(bytes) ==> self.state()==ReadStatus::Ready && bytes@==self.prefix().skip(4),
    {
        if !matches!(self.status(),ReadStatus::Ready) || self.bytes.len()<4 || self.taken {return None;}
        let mut body=Vec::new();
        let mut i=4;
        while i<self.bytes.len()
            invariant 4<=i<=self.bytes.len(), body@==self.bytes@.subrange(4,i as int),
            decreases self.bytes.len()-i,
        {
            body.push(self.bytes[i]);
            assert(body@ =~= self.bytes@.subrange(4,i+1));
            i+=1;
        }
        assert(body@ =~= self.prefix().skip(4));
        Some(body)
    }
}
}
