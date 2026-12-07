"""Expose the fixed NK client finish and the issued responder split through erased contracts."""
from pathlib import Path


def stage(work, once):
    path = work / "handshake.rs"
    source = once(path.read_text(), "    type Transport: Transport;",
                  """    type Transport: Transport;
    spec fn complete_client_finish() -> bool;
    spec fn reply_keys(&self,reply:Seq<u8>)->(Seq<u8>,Seq<u8>);
    spec fn current_keys(&self)->(Seq<u8>,Seq<u8>);
    spec fn server_split(t:Self::Transport)->bool;
    spec fn transport_fresh(t:Self::Transport)->bool;
    spec fn transport_keys(t:Self::Transport)->(Seq<u8>,Seq<u8>);""")
    source = once(source, "            match result { Ok(n) => n <= 1 &&", """            Self::complete_client_finish() && old(self).endpoint()==Endpoint::Client
                && old(self).accepts(message@) ==> result is Ok,
            result is Ok && old(self).endpoint()==Endpoint::Client ==>
                final(self).current_keys()==old(self).reply_keys(message@),
            match result { Ok(n) => n <= 1 &&""")
    source = once(source, "        ensures match result { Some(t)", """        ensures Self::complete_client_finish() && self.endpoint()==Endpoint::Client ==> result is Some,
            result matches Some(t) ==> Self::transport_fresh(t),
            result matches Some(t) ==> Self::transport_keys(t)==self.current_keys(),
            result matches Some(t) ==> (self.endpoint()==Endpoint::Server ==> Self::server_split(t)),
            match result { Some(t)""")
    source = once(source, "    ensures match result { Some(t) => t.session() == state.session()\n        && t.endpoint() == Endpoint::Client",
                  """    ensures H::complete_client_finish() && second.len()==48 && state.accepts(second@)
            && state.payload_length(second@)==0 ==> result is Some,
        result matches Some(t) ==> H::transport_fresh(t),
        result matches Some(t) ==> H::transport_keys(t)==state.reply_keys(second@),
        match result { Some(t) => t.session() == state.session()
        && t.endpoint() == Endpoint::Client""")
    source = once(source, "        && t.endpoint() == Endpoint::Server && state.accepts(first@)",
                  "        && H::transport_fresh(t) && H::server_split(t) && t.endpoint() == Endpoint::Server && state.accepts(first@)")
    path.write_text(source)
    path = work / "server.rs"
    source = once(path.read_text(), "Some((t,q,r))=>t.session()==self.session()",
                  "Some((t,q,r))=>H::transport_fresh(t) && H::server_split(t) && t.session()==self.session()")
    anchor = "    ensures started.session().key@==encoded.subrange(4,36),"
    source = once(source, anchor, anchor + """
        started.request_limit()==request && request==offer::word(encoded,164),
        started.response_limit()==response && response==offer::word(encoded,168),""")
    path.write_text(source)
    path = work / "noise_nk.rs"
    source = once(path.read_text(), "    type Transport=Channel<P>;", """    type Transport=Channel<P>;
    open spec fn complete_client_finish()->bool {true}
    closed spec fn reply_keys(&self,reply:Seq<u8>)->(Seq<u8>,Seq<u8>) {
        client_keys::<P>(self.session.key@,self.first_secret(),reply)
    }
    closed spec fn current_keys(&self)->(Seq<u8>,Seq<u8>) {
        match self.state {Stage::Established(c)=>(c.send_key(),c.receive_key()),_=>(Seq::empty(),Seq::empty())}
    }
    open spec fn server_split(c:Channel<P>)->bool {issued_split(c)}
    open spec fn transport_fresh(c:Channel<P>)->bool {!c.failed() && !c.send_used() && !c.receive_used()}
    open spec fn transport_keys(c:Channel<P>)->(Seq<u8>,Seq<u8>) {(c.send_key(),c.receive_key())}""")
    source = once(source, "    ensures match result {Some(c)=>c.session()==i.session()", """    ensures accepts_packet::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),second@) ==> result is Some,
        match result {Some(c)=>c.session()==i.session()""")
    source = once(source, "                    assert(prior.accepts(message@));\n                    assert(c.transcript() =~= prior.transcript().push(message@));", """                    assert(prior.accepts(message@));
                    let key=i.session().key@;
                    let s=i.ephemeral();
                    let ck1=hkdf_first::<P>(protocol_model(),P::dh_model(s,key).unwrap());
                    assert(ck1==i.chaining());
                    assert(ck==hkdf_first::<P>(ck1,P::dh_model(s,message@.take(32)).unwrap()));
                    assert(c.transcript() =~= prior.transcript().push(message@));""")
    source = once(source, "c.session()==r.session() && c.endpoint()==Endpoint::Server",
                  "c.session()==r.session() && c.endpoint()==Endpoint::Server && !c.failed() && !c.send_used() && !c.receive_used()")
    source = once(source, "c.session()==i.session() && c.endpoint()==Endpoint::Client",
                  "c.session()==i.session() && c.endpoint()==Endpoint::Client && !c.failed() && !c.send_used() && !c.receive_used()")
    source = once(source, "Stage::Established(c) => if c.session()==self.session && c.endpoint()==self.endpoint",
                  """Stage::Established(c) => if c.session()==self.session && c.endpoint()==self.endpoint
                && !c.failed() && !c.send_used() && !c.receive_used()""")
    anchor = "            final(self).seal_calls()==old(self).seal_calls()+1,final(self).open_calls()==old(self).open_calls(),"
    source = once(source, anchor, anchor + """
            result matches Ok(n) ==> n==plaintext.len()+16,
            !old(self).failed() && !old(self).send_used() && plaintext.len()<=65519
                && old(ciphertext).len()>=plaintext.len()+16 ==> result is Ok,""")
    predecessor = Path(__file__).resolve().parent.parent / "shared-responder-v2"
    source += "\nverus! {\n" + (predecessor / "issued_split.rs.in").read_text() + (
        predecessor / "registered_client_agreement.rs.in").read_text() + "\n}\n"
    source = once(source, "        read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@",
                  "        ephemeral.len()==32 && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@")
    source = once(source, "                      read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message@",
                  "                      ephemeral.len()==32 && read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),message@")
    source = once(source, "                    assert(c.transcript().take(1) =~= prior.transcript().push(message@));",
                  """                    assert(c.transcript().take(1) =~= prior.transcript().push(message@));
                    assert(derived_server_keys(c,r.private(),ck1,h1,e,ck2,h2));
                    assert(issued_split(c));""")
    source = once(source, "Stage::NewResponder(r) => if self.endpoint",
                  "Stage::NewResponder(r) => if initialized_responder(r) && self.endpoint")
    source = once(source, "Stage::PendingResponder(c,second) => if self.endpoint",
                  "Stage::PendingResponder(c,second) => if !c.failed() && !c.send_used() && !c.receive_used() && issued_split(c) && self.endpoint")
    source = once(source, "Stage::Established(c) => if c.session()==self.session",
                  "Stage::Established(c) => if (self.endpoint!=Endpoint::Server || issued_split(c)) && c.session()==self.session")
    path.write_text(source)
    path = work / "client.rs"
    source = once(path.read_text(), "        ensures match result { Some(c) => c.valid() && c.approval()==self.approval()", """        ensures H::complete_client_finish() ==> ((result is Some)==(second.len()==48
            && self.state().accepts(second@) && self.state().payload_length(second@)==0)),
            self.state().session()==self.session() && self.state().transcript()[0]==self.first(),
        result matches Some(c) ==> H::transport_fresh(c.transport()),
            result matches Some(c) ==> H::transport_keys(c.transport())==self.state().reply_keys(second@),
            match result { Some(c) => c.valid() && c.approval()==self.approval()""")
    path.write_text(source)
    # A valid first flight can fail only at write or flush.
    path = work / "effects.rs"
    source = once(path.read_text(), "        result is Ok ==> final(io).observed()==old(io).observed()+frame(bytes@),", """        result is Ok ==> final(io).observed()==old(io).observed()+frame(bytes@),
        0<bytes.len()<=maximum && bytes.len()<=u32::MAX ==> result is Ok || result==Err(Error::Io),""")
    source = once(source, "        extension(old(io).observed(),final(io).observed(),frame(event.bytes())),", """        extension(old(io).observed(),final(io).observed(),frame(event.bytes())),
        0<bytes.len()<=maximum && bytes.len()<=u32::MAX ==> report.result is Ok || report.result==Err(Error::Io),""")
    path.write_text(source)
