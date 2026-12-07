verus! {
impl Driver {
    pub(crate) fn registered_context(&self, attempt:usize)->(owner:Option<usize>)
        ensures owner matches Some(c) ==> c==self.label(Input::InitiatorSend,attempt).context,
    {
        if attempt<self.attempts.slots.len() {Some(self.attempts.slots[attempt].owner)} else {None}
    }
}
}
