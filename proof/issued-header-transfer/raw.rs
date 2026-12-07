// Added inside stream::Checked, so the continuation uses the same underlying Raw.
verus! {
impl<S:Raw> Checked<S> {
    pub fn write_return(&mut self, offered:&[u8])->(r:Step)
        ensures final(self).received()==old(self).received(),match r {
            Step::Progress(n)=>n<=offered.len()
                && final(self).observed()==old(self).observed()+offered@.take(n as int),
            _=>final(self).observed()==old(self).observed(),
        }
    { self.inner.write_once(offered) }
}
}
