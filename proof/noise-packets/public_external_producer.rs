// Connects the public-poll specialization to the original producer's model relation.
verus! {
pub open spec fn status_matches(cancel:bool,c:Completion)->bool {
    match c { Completion::Complete(_)=>!cancel,Completion::Cancelled=>cancel,
        Completion::Rejected=>true,Completion::Failed=>false }
}
impl PublicProducer<'_> {
    pub closed spec fn event(&self)->bool {self.cancelled}
    pub fn invoke_public(&mut self,request:&[u8],output:&mut[u8])->(c:Completion)
        requires old(self).ready(),
        ensures final(self).ready(),final(output).len()==old(output).len(),
            final(self).calls()==old(self).calls().push((request@,final(output)@,c)),
            old(self).allowed(request@,final(output)@,c),status_matches(old(self).event(),c),
    {
        let completion=self.run(request,output);
        proof { self.trace=Ghost(self.trace@.push((request@,output@,completion))); }
        completion
    }
}
pub proof fn public_external_record(producer: &PublicProducer,
    request: Seq<u8>, produced: Seq<u8>, completion: Completion, record: Seq<u8>)
    requires records::request_valid(request, 61440),
        producer.allowed(request.subrange(9,request.len() as int),produced,completion),
        confined_boundary::composition::response_for(request,produced,completion,record,MAX_OUTPUT),
    ensures permitted_response(producer.weights(),producer.shape(),request,produced,completion,record,MAX_OUTPUT),
{}
}
