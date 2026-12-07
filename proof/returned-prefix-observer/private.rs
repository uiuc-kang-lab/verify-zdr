verus! {
impl<P:Primitives,N:Initiator,H:Handler> Book<P,N,H>{
    pub fn private_status(&self)->(v:Option<bool>)
        requires self.valid(),
        ensures v==if (self.failure() matches Some(Failure::Finish(_))) && !tape::vote(self.history(),self.target(),self.status()){None}else{
            Some(tape::vote(self.history(),self.target(),self.status()))},
    {
        match self.failed{Some(Failure::Finish(_)) if !self.hit=>None,_=>Some(self.hit)}
    }
}
}
