verus! {
pub open spec fn scheduled_status(s:Phase,c:Completion)->bool {
    match c {Completion::Complete(_)=>s==Phase::Active, Completion::Cancelled=>s!=Phase::Active,
        Completion::Rejected=>s==Phase::Active,Completion::Failed=>false}
}
impl<S:NextPoll> ScheduledProducer<'_,S> {
    pub closed spec fn polls(&self)->Polls<S> {self.cancelled}
    pub fn exhausted(&self)->(v:bool) ensures v==(self.polls().state()==Phase::Missing),{self.cancelled.exhausted()}
    pub fn invoke_scheduled(&mut self,request:&[u8],output:&mut[u8])->(c:Completion)
        requires old(self).ready(),old(self).polls().valid(),old(self).polls().state()==Phase::Active,
        ensures final(self).ready(),final(output).len()==old(output).len(),
            final(self).polls().follows(old(self).polls()),final(self).polls().seen().len()<=old(self).polls().seen().len()+2304,scheduled_status(final(self).polls().state(),c),
            final(self).calls()==old(self).calls().push((request@,final(output)@,c)),
            old(self).allowed(request@,final(output)@,c),
    {
        let completion=self.run(request,output);
        proof { self.trace=Ghost(self.trace@.push((request@,output@,completion))); }
        completion
    }
}
pub proof fn scheduled_record<S:NextPoll>(producer:&ScheduledProducer<S>,
    request:Seq<u8>,produced:Seq<u8>,completion:Completion,record:Seq<u8>)
    requires records::request_valid(request,61440),producer.allowed(request.subrange(9,request.len() as int),produced,completion),
        confined_boundary::composition::response_for(request,produced,completion,record,MAX_OUTPUT),
    ensures permitted_response(producer.weights(),producer.shape(),request,produced,completion,record,MAX_OUTPUT),
{}
}
