verus! {
impl<S:NextPoll> ScheduledProducer<'_,S> {
    pub fn into_live(self)->(s:S) ensures s==self.polls().issuer(),{self.cancelled.into_issuer()}
    // Live-source specialization of the ordinary producer. The generator retains
    // the actual booleans in its original four places.
    pub fn invoke_live(&mut self,request:&[u8],output:&mut[u8])->(c:Completion)
        requires old(self).ready(),old(self).polls().valid(),old(self).polls().state()==Phase::Active,old(self).polls().seen().len()==0,
        ensures final(self).ready(),final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),
            final(self).polls().follows(old(self).polls()),final(output).len()==old(output).len(),
            final(self).calls()==old(self).calls().push((request@,final(output)@,c)),old(self).allowed(request@,final(output)@,c),
            allowed(old(self).weights(),old(self).shape(),request@,final(output)@,c),
            ({let seen=gv::effective(final(self).polls().seen());let n=enrolled_callback_port::baseline(old(self).weights(),old(self).shape(),request@,old(output).len() as nat);
                &&& actual_status(c)==ordinary_status(old(self).weights(),old(self).shape(),request@,old(output).len() as nat,seen)
                &&& gv::stopped_prefix(n.1,seen)
            }),
    {
        let c=self.run_addressed(request,output);
        proof{self.trace=Ghost(self.trace@.push((request@,output@,c)));}
        c
    }
}
}
