//! Identify the transport still held by the provider after its last issued response.
use super::*;

verus! {
impl<P:Primitives,G:RawPort> Port<P,G> {
    pub closed spec fn current_transport(&self)->Option<Pair<P>> {
        match self.engine {Some(engine)=>Some(engine.pair),None=>None}
    }

    pub proof fn last_seal(&self,ctx:usize,msg:Seq<u8>)
        requires self.sent().len()>0,raw::published_length(Some(self.sent().last()),ctx,msg).is_some(),
        ensures ({
            let row=self.sent().last();let cipher=row.1.unwrap()->Response_1@;
            &&& self.enrolled().is_some()
            &&& self.current_transport() matches Some(pair) && pair.valid() && pair.stable_keys(&self.enrolled().unwrap())
                && pair.stage()==Phase::ResponseOnWire && pair.on_wire()==Some((msg,cipher))
        }),
    {
        let i=self.sent().len()-1;
        assert(relation(self.enrolled(),self.marks@[i],self.sent()[i].0,self.sent()[i].1,self.marks@[i+1]));
        assert(self.mark()==self.marks@[i+1]);
        match self.engine {Some(engine)=>{match engine.stage {Stage::ResponseOnWire=>{},_=>{}}},None=>{}}
    }
}
}
