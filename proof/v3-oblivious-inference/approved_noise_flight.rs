// Appended inside the concrete Noise module for access to the pending state.
verus! {
pub open spec fn first_packet<P:Primitives>(key:Seq<u8>,binding:Seq<u8>,secret:Seq<u8>)->Option<Seq<u8>> {
    let protocol=protocol_model();
    let transcript=P::sha(P::sha(protocol+binding)+key);
    match crate::noise_encoding::prepare::<P>(protocol,transcript,secret,key) {
        Some(state)=>Some(state.packet),None=>None,
    }
}

// Used only for accepted replies, where both DH calls succeeded.
pub open spec fn client_keys<P:Primitives>(peer:Seq<u8>,secret:Seq<u8>,reply:Seq<u8>)->(Seq<u8>,Seq<u8>) {
    let ck1=hkdf_first::<P>(protocol_model(),P::dh_model(secret,peer).unwrap());
    let ck2=hkdf_first::<P>(ck1,P::dh_model(secret,reply.take(32)).unwrap());
    (hkdf_first::<P>(ck2,Seq::empty()),hkdf_second::<P>(ck2,Seq::empty()))
}
pub open spec fn reply_valid<P:Primitives>(key:Seq<u8>,binding:Seq<u8>,secret:Seq<u8>,reply:Seq<u8>)->bool {
    let protocol=protocol_model();
    let h=P::sha(P::sha(protocol+binding)+key);
    match crate::noise_encoding::prepare::<P>(protocol,h,secret,key) {
        Some(first)=>crate::noise_encoding::process::<P>(first.chaining,first.transcript,secret,reply) is Some,
        None=>false,
    }
}

// Two draws may disagree as raw byte strings. Only their two X25519
// results enter the remainder of a successful first-flight computation.
pub proof fn equivalent_first_draws<P:Primitives>(key:Seq<u8>,binding:Seq<u8>,a:Seq<u8>,b:Seq<u8>)
    requires P::public_model(a)==P::public_model(b),P::dh_model(a,key)==P::dh_model(b,key),
    ensures first_packet::<P>(key,binding,a)==first_packet::<P>(key,binding,b),
{}
impl<P:Primitives> Handshake<P> {
    pub closed spec fn first_secret(&self)->Seq<u8> {
        match self.state {Stage::PendingInitiator(i)=>i.ephemeral(),_=>Seq::empty()}
    }
    pub proof fn reply_origin(&self,reply:Seq<u8>)
        requires self.endpoint()==Endpoint::Client,self.stage()==1,
        ensures self.reply_keys(reply)==client_keys::<P>(self.session().key@,self.first_secret(),reply),
            self.accepts(reply) ==> P::dh_model(self.first_secret(),reply.take(32)) is Some,
            self.payload_length(reply)==0, self.accepts(reply)==reply_valid::<P>(
            self.session().key@,self.session().binding@,self.first_secret(),reply),
    {
        if let Stage::PendingInitiator(i)=self.state {
            let key=i.session().key@;
            let secret=i.ephemeral();
            let protocol=protocol_model();
            let h=P::sha(P::sha(protocol+i.session().binding@)+key);
            crate::noise_encoding::emitted_packet_refines_schedule::<P>(protocol,h,secret,key,
                i.first(),i.chaining(),i.transcript_hash());
            let ck=i.chaining(); let h=i.transcript_hash();
            if self.accepts(reply) {
                let (c,t)=choose|c:Seq<u8>,t:Seq<u8>| read_relation::<P>(ck,h,secret,reply,c,t);
                crate::noise_encoding::received_packet_refines_schedule::<P>(ck,h,secret,reply,c,t);
            } else if let Some((c,t))=crate::noise_encoding::process::<P>(ck,h,secret,reply) {
                let shared=P::dh_model(secret,reply.take(32)).unwrap();
                crate::noise_encoding::hkdf_expression::<P>(ck,shared);
                assert(reply.skip(32) =~= reply.subrange(32,48));
                assert(read_relation::<P>(ck,h,secret,reply,c,t));
            }
        }
    }
    pub proof fn registered_reply_keys(&self,server:Channel<P>,reply:Seq<u8>)
        requires self.endpoint()==Endpoint::Client,self.stage()==1,self.accepts(reply),
            dh_agreement::<P>(),issued_split(server),server.session()==self.session(),
            server.transcript()==seq![self.transcript()[0],reply],
        ensures self.reply_keys(reply)==(server.receive_key(),server.send_key()),
    {
        if let Stage::PendingInitiator(i)=self.state {
            let (ck,h)=choose|ck:Seq<u8>,h:Seq<u8>| read_relation::<P>(
                i.chaining(),i.transcript_hash(),i.ephemeral(),reply,ck,h);
            let rx=hkdf_first::<P>(ck,Seq::empty()); let tx=hkdf_second::<P>(ck,Seq::empty());
            registered_split_agrees(i,server,reply,rx,tx);
            assert(i.chaining()==hkdf_first::<P>(protocol_model(),P::dh_model(i.ephemeral(),self.session().key@).unwrap()));
            assert(ck==hkdf_first::<P>(i.chaining(),P::dh_model(i.ephemeral(),reply.take(32)).unwrap()));
        }
    }
    pub proof fn first_origin(&self)
        requires self.endpoint()==Endpoint::Client,self.stage()==1,
        ensures self.first_secret().len()==32, self.transcript()[0].len()==48,
            self.transcript()[0].take(32)==P::public_model(self.first_secret()),
            P::dh_model(self.first_secret(),self.session().key@) is Some,
            first_packet::<P>(self.session().key@,self.session().binding@,self.first_secret())==Some(self.transcript()[0]),
    {
        match self.state {
            Stage::PendingInitiator(i)=>{
                let s=i.session();
                assert(write_relation::<P>(protocol_model(),P::sha(P::sha(protocol_model()+s.binding@)+s.key@),
                    i.ephemeral(),s.key@,i.first(),i.chaining(),i.transcript_hash()));
                assert(i.first().take(32) =~= P::public_model(i.ephemeral()));
                crate::noise_encoding::hkdf_expression::<P>(protocol_model(),P::dh_model(i.ephemeral(),s.key@).unwrap());
            },
            _=>{},
        }
    }
}
}
