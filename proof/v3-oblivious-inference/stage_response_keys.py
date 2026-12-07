"""Carry the receive slot and the actual receipt writer's result through V3 delivery."""
from pathlib import Path
import shutil


def stage(work, once, erasure):
    here = Path(__file__).resolve().parent
    path = work / "noise_nk.rs"
    source = once(path.read_text(), "            match result {Ok(n)=>n<=final(plaintext).len()", """            result matches Ok(n) ==> n+16==ciphertext.len() && !final(self).failed(),
            !old(self).failed() && !old(self).receive_used() && 16<=ciphertext.len()<=65535
                && old(plaintext).len()>=ciphertext.len()-16 && old(self).incoming(ciphertext@) is Some ==> result is Ok,
            match result {Ok(n)=>n<=final(plaintext).len()""")
    source = once(source, "            match result {Ok(n)=>n<=final(ciphertext).len()", """            result is Ok ==> !final(self).failed(),
            match result {Ok(n)=>n<=final(ciphertext).len()""")
    path.write_text(source)
    path = work / "operations.rs"
    source = once(path.read_text(), "        ok ==> ({", """        ok ==> !final(ch).failed() && final(ch).receive_used()==old(ch).receive_used()
            && final(ch).receive_key()==old(ch).receive_key(),
        ok ==> ({""")
    source = once(source, "    ensures zero(final(scratch)@),out.is_none()", """    ensures final(ch).send_key()==old(ch).send_key(), final(ch).send_used()==old(ch).send_used(),
        out is Some ==> !final(ch).failed(),
        (out is Some)==(!old(ch).failed() && !old(ch).receive_used()
            && open_ready(*k,cap,wire@,old(scratch).len() as nat,old(dest).len() as nat)
            && acceptable::<P>(*k,cap,old(ch).receive_key(),wire@)),
        zero(final(scratch)@),out.is_none()""")
    source = once(source, "    let decrypted=ch.open_once(cipher,scratch);", """    proof {
        old(ch).packet_operations(cipher@,Seq::empty());
        assert(cipher@ =~= wire@.skip(4));
    }
    let decrypted=ch.open_once(cipher,scratch);""")
    path.write_text(source + """
verus! {
pub open spec fn acceptable<P:Primitives>(k:Kind,cap:u32,key:Seq<u8>,wire:Seq<u8>)->bool {
    match P::open_model(key,0,Seq::empty(),wire.skip(4)) {
        Some(p)=>exists|m:Seq<u8>| #[trigger] codec::formatted(p,m,cap,resp(k)) && valid(k,cap,m),
        None=>false,
    }
}
}
""")
    source = once(path.read_text(), "    let out=unpack(k,cap,scratch,dest);", """    proof {
        if acceptable::<P>(*k,cap,old(ch).receive_key(),wire@) {
            let m=choose|m:Seq<u8>| #[trigger] codec::formatted(received,m,cap,resp(*k)) && valid(*k,cap,m);
            assert(codec::formatted(scratch@,m,cap,resp(*k)));
        }
    }
    let out=unpack(k,cap,scratch,dest);""")
    path.write_text(source)
    path = work / "receipt.rs"
    shutil.copyfile(here / "contiguous_receipt.rs", work / "contiguous_receipt.rs")
    source = once(path.read_text(), "verus! {", '#[path="contiguous_receipt.rs"] mod contiguous_receipt;\nverus! {')
    source = once(source, "effects::write_frame(io,&digest,32).is_err()", "!contiguous_receipt::send(io,&digest)")
    source = once(source, "        delivered matches Some(n) ==> n<=final(output).len()", """        delivered matches Some(n) ==> n<=final(output).len()
            && 4+n<=final(ch).received().last().len()
            && 256*(final(ch).received().last()[2] as int)+final(ch).received().last()[3] as int==n""")
    original_receipt = source
    source = once(source, "output:&mut[u8])->(delivered", "output:&mut[u8],attempt:&mut Ghost<Option<bool>>)->(delivered")
    source = once(source, "    ensures operations::zero", """    ensures (final(attempt)@ is Some)==(!old(ch).failed() && !old(ch).receive_used()
            && operations::open_ready(Kind::Response(*id),cap,wire@,old(scratch).len() as nat,old(output).len() as nat)
            && operations::acceptable::<P>(Kind::Response(*id),cap,old(ch).receive_key(),wire@)),
        (delivered is Some)==(final(attempt)@==Some(true)),
        final(attempt)@ is None ==> final(io).observed()==old(io).observed(),
        operations::zero""")
    source = once(source, "    let Some(n)=operations::open", "    proof {*attempt=Ghost(None);}\n    let Some(n)=operations::open")
    source = once(source, "if !contiguous_receipt::send(io,&digest) {", """if !contiguous_receipt::send(io,&digest) {
        proof {*attempt=Ghost(Some(false));}""")
    path.write_text(once(source, "    Some(n)", "    proof {*attempt=Ghost(Some(true));}\n    Some(n)"))
    path = work / "client.rs"
    source = once(path.read_text(), "    pub closed spec fn request_id(&self)->Seq<u8> {self.id@}",
                  """    pub closed spec fn response_kind(&self)->PaddedKind {PaddedKind::Response(self.id)}
    pub closed spec fn request_id(&self)->Seq<u8> {self.id@}""")
    for first in ("                &&& next.transport().session()==self.transport().session() && next.transport().transcript()",
                  "                            &&& next.transport().session()==self.transport().session()\n"):
        source = once(source, first, """                &&& next.response_kind()==PaddedKind::Response(*id)
                &&& !next.transport().failed() && next.transport().receive_used()==self.transport().receive_used()
                &&& next.transport().receive_key()==self.transport().receive_key()
""" + first)
    source = once(source, "dest:&mut[u8])->(release:", "dest:&mut[u8],attempt:&mut Ghost<Option<bool>>)->(release:")
    eligible = """!self.transport().failed() && !self.transport().receive_used()
            && padded_ops::open_ready(self.response_kind(),self.approval().max_response,wire@,old(scratch).len() as nat,old(dest).len() as nat)
            && padded_ops::acceptable::<P>(self.response_kind(),self.approval().max_response,self.transport().receive_key(),wire@)"""
    source = once(source, "        ensures final(io).received()==old(io).received(),\n            padded_effects::extension",
                  f"""        ensures (final(attempt)@ is Some)==({eligible}),
            (release is Some)==(final(attempt)@==Some(true)),
            final(attempt)@ is None ==> final(io).observed()==old(io).observed(),
            final(io).received()==old(io).received(),
            padded_effects::extension""")
    source = once(source, "self.response_cap,wire,scratch,dest) else", "self.response_cap,wire,scratch,dest,attempt) else")
    source = once(source, "                &&& p.subrange(4,4+n as int)==m", """                &&& 4+n<=p.len()
                &&& 256*(p[2] as int)+p[3] as int==n
                &&& p.subrange(4,4+n as int)==m""")
    original_client = (here.parent / "padded-approved-session/approved.rs").read_text()
    reader = (here.parent / "padded-client-read/client_read.rs").read_text()
    original_reader = reader
    reader = once(reader, "                &&& raw.subrange(4,4+n as int)==m", """                &&& 4+n<=raw.len()
                &&& 256*(raw[2] as int)+raw[3] as int==n
                &&& raw.subrange(4,4+n as int)==m""")
    reader = once(reader, "dest:&mut[u8])->(result", "dest:&mut[u8],attempt:&mut Ghost<Option<bool>>)->(result")
    eligible = eligible.replace("wire@", "final(wire)@")
    reader = once(reader, "        ensures padded_ops::zero", f"""        ensures final(wire).len()==old(wire).len(),
            (final(attempt)@ is Some)==(
            old(wire).len()==self.approval().max_response+34 && final(io).received().len()==old(io).received().len()+old(wire).len()
            && {eligible}),
            (result is Delivered)==(final(attempt)@==Some(true)),
            final(attempt)@ is None ==> final(io).observed()==old(io).observed(),
            padded_ops::zero""")
    reader = once(reader, "        composition::clear(scratch);", "        proof {*attempt=Ghost(None);}\n        composition::clear(scratch);")
    reader = once(reader, "self.deliver::<I,D>(io,wire,scratch,dest)", "self.deliver::<I,D>(io,wire,scratch,dest,attempt)")
    # Only the observed result is threaded through the two caller bodies.
    for original, observed, name in ((original_receipt, (work / "receipt.rs").read_text(), "deliver"),
            (original_client, source, "deliver"), (original_reader, reader, "read_and_deliver")):
        def erased(text):
            return erasure["erase"](erasure["body"](text.replace("\n    {", "\n{"), name))
        tokens = erased(observed)
        erasure["replace_tokens"](tokens, "dest,attempt)", "dest)")
        if tokens != erased(original):
            raise ValueError(f"changed executable response body in {name}")
    path.write_text(source + reader)
    shutil.copyfile(here.parent / "padded-fixed-read/reader.rs", work / "fixed_read.rs")
    with (work / "lib.rs").open("a") as out:
        out.write("\npub mod fixed_read;\n")
