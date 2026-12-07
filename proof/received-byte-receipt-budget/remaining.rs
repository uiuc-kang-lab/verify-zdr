// Compiled in the original capture module, reading only its public frame lengths.
verus! {
impl Capture {
    pub fn remaining<D:Hash>(&self)->(n:usize)
        requires self.valid::<D>(),
        ensures n==self.limit()-self.bytes().len(),
    { self.expected-self.body.len() }
}
}
