// Compiled in the defining module of the original public activation buffer.
verus! {
impl Buffer {
    pub fn at(&self,offset:usize)->(ok:bool) ensures ok==(offset==self.offset()), {self.offset==offset}
}
}
