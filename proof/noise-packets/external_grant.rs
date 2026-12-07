// Inside the staged, roster-enrolled measured_prelude::owned module.
verus! {
pub struct ExternalGrant {
    owner:Label, session:Session, first:[u8;48], second:[u8;48],
    wire:Vec<u8>, request:Vec<u8>, record:Vec<u8>,
}
impl ExternalGrant {
    pub closed spec fn who(&self)->Label {self.owner}
    pub closed spec fn binding(&self)->Session {self.session}
    pub closed spec fn transcript(&self)->Seq<Seq<u8>> {seq![self.first@,self.second@]}
    pub closed spec fn wire(&self)->Seq<u8> {self.wire@}
    pub closed spec fn request(&self)->Seq<u8> {self.request@}
    pub closed spec fn record(&self)->Seq<u8> {self.record@}

    pub fn release(self,owner:Label,session:Session,first:&[u8;48],second:&[u8],
        wire:&[u8],opened:&[u8])->(v:Option<Vec<u8>>)
        ensures v.is_some()==(self.who()==owner && self.binding()==session && self.transcript()==seq![first@,second@]
            && self.wire()==wire@ && self.request()==opened@),
            v matches Some(bytes) ==> bytes@==self.record(),
    {
        if self.owner.client!=owner.client || self.owner.attempt!=owner.attempt
            || !crate::same_digest(&self.session.key,&session.key) || !crate::same_digest(&self.session.binding,&session.binding)
            || !crate::policy::same_bytes(&self.first,first) || !crate::policy::same_bytes(&self.second,second)
            || !crate::policy::same_bytes(&self.wire,wire) || !crate::policy::same_bytes(&self.request,opened) {return None;}
        assert(self.session.key =~= session.key && self.session.binding =~= session.binding);
        assert(self.transcript() =~= seq![first@,second@]);
        Some(self.record)
    }
}

// Retain exactly the private output released to this registered client's receiver.
pub fn external_grant<C:nk::Primitives,H:Handler,D:nk::Primitives>(
    r:&mut Ready<C,H>,t:Ticket<D>,wire:&[u8])->(v:Option<ExternalGrant>)
    requires old(r).producer().ready(), t.minted(),
    ensures final(r).consumed(),
        v matches Some(g) ==> {
            &&& g.who()==old(r).who() && g.who()==t.who() && g.binding()==t.link().0 && g.transcript()==t.link().1
            &&& g.request()==t.submitted() && g.wire()==wire@ && g.wire()==t.sealed()
            &&& records::response_valid(g.record(),t.owner_id(),old(r).limits().1 as usize)
            &&& exists|buf:Seq<u8>,end:Completion|
                final(r).producer().calls()==old(r).producer().calls().push((g.request().skip(9),buf,end))
                && old(r).producer().allowed(g.request().skip(9),buf,end)
                && composition::response_for(g.request(),buf,end,g.record(),old(r).limits().1 as usize)
        },
{
    let owner=t.label; let session=t.session; let first=t.first; let second=t.second;
    let mut request=Vec::new(); request.extend_from_slice(&t.plain);
    let mut cipher=Vec::new(); cipher.extend_from_slice(wire);
    let answer=submit(r,t,wire)?;
    let (label,record)=answer.receive()?;
    assert(owner==label);
    Some(ExternalGrant{owner,session,first,second,wire:cipher,request,record})
}
}
