// This getter is in the original Header module. An index at the writer's
// cursor is never returned. The ahead-of-return suffix is inaccessible.
verus! {
impl Header {
    pub fn committed_tail(&self,n:usize)->(part:alloc::vec::Vec<u8>)
        requires self.valid(), n<=self.done(),
        ensures part@==self.wire().subrange(self.done() as int-n as int,self.done() as int),
    {
        let mut part=alloc::vec::Vec::new();
        let begin=self.done-n;
        let mut i=begin;
        while i<self.done
            invariant self.valid(), n<=self.done(), begin==self.done-n,begin<=i<=self.done,
                part@==self.wire().subrange(begin as int,i as int),
            decreases self.done-i,
        {
            part.push(self.wire[i]);
            assert(self.wire().subrange(begin as int,i as int).push(self.wire()[i as int])
                =~= self.wire().subrange(begin as int,i as int+1));
            i+=1;
        }
        part
    }
}
}
