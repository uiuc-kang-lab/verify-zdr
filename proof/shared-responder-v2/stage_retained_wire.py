"""Add erased I/O contracts to the measured-prefix replay and the service source."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ideal-attestation"))
import check_dummy_epoch as epoch


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"ambiguous source anchor: {old!r}")
    return source.replace(old, new)


def section(source, start, stop, changes):
    first = source.index(start)
    end = source.index(stop, first)
    part = source[first:end]
    for old, new in changes:
        part = once(part, old, new)
    return source[:first] + part + source[end:]


def annotate_frames(s):
    i=s.index('pub trait Io {');j=s.index('\n}',i)+2
    raw=s[i:j]; audited=once(raw,'    spec fn received','    spec fn log(&self)->Calls;\n    spec fn received')
    audited=once(audited,'ensures final(bytes)', '''ensures final(self).log()==old(self).log().push(Call::Read(old(bytes)@.len(),final(self).received().skip(old(self).received().len() as int),ok)),
            final(bytes)''')
    audited=once(audited,'ensures final(self).received()', '''ensures final(self).log()==old(self).log().push(Call::Write(bytes@,final(self).observed().skip(old(self).observed().len() as int),ok)),
            final(self).received()''')
    audited=once(audited,'ensures final(self).observed()', '''ensures final(self).log()==old(self).log().push(Call::Flush(ok)),
            final(self).observed()''')
    s=s[:i]+audited+'\n'+(HERE/'wire_io.rs.in').read_text()+(HERE/'adaptive_wire.rs.in').read_text()+s[j:]
    s=section(s,'pub fn read_frame','pub fn write_frame',[
     ('    ensures final(io)', '''    ensures read_outcome(final(io).received().skip(old(io).received().len() as int),old(bytes)@.len(),maximum as nat)==result,
        final(io).log()==old(io).log()+reads(final(io).received().skip(old(io).received().len() as int),old(bytes)@.len(),maximum as nat,result),
        final(io)'''),
     ('    if !io.read_exact(&mut header)', '''    let ghost history=io.log();
    if !io.read_exact(&mut header)'''),
     ('            assert(frame_read(Err(Error::Io),header@.take(k),bytes@,maximum));','''            assert(io.received().skip(start.len() as int) =~= header@.take(k));
            assert(history+seq![Call::Read(4,header@.take(k),false)] =~= io.log());
            assert(frame_read(Err(Error::Io),header@.take(k),bytes@,maximum));'''),
     ('    let n=offer::read_word(&header,0) as usize;', '''    assert(io.received().skip(start.len() as int) =~= header@);
    assert(header@.take(4) =~= header@);
    assert(history+seq![Call::Read(4,header@,true)] =~= io.log());
    let n=offer::read_word(&header,0) as usize;'''),
     ('        assert(wire.skip(4) =~= bytes@.take(k));','''        assert(wire.skip(4) =~= bytes@.take(k));
        assert(wire.take(4) =~= header@);
        assert(io.received().skip(start.len() as int) =~= wire);
        assert(io.received().skip((start+header@).len() as int) =~= wire.skip(4));
        assert(io.log() =~= history+seq![Call::Read(4,header@,true),Call::Read(n as nat,wire.skip(4),ok)]);''')])
    s=section(s,'pub fn write_frame','/// Append one approved',[
     ('    ensures final(io)','''    ensures writes(bytes@,final(io).observed().skip(old(io).observed().len() as int),maximum as nat,result,final(io).log().skip(old(io).log().len() as int)),
        prefix_calls(old(io).log(),final(io).log()),
        final(io)'''),
     ('    let ghost before=io.observed();','''    let ghost before=io.observed();
    let ghost hist=io.log();'''),
     ('            assert(full.take(n) =~= header@.take(n));','''            assert(io.observed().skip(before.len() as int) =~= header@.take(n));
            assert(io.log().skip(hist.len() as int) =~= seq![Call::Write(header@,header@.take(n),false)]);
            assert(full.take(n) =~= header@.take(n));'''),
     ('    let ghost before_body=io.observed();','''    assert(io.observed().skip(before.len() as int) =~= header@);
    let ghost before_body=io.observed();'''),
     ('        assert(extension(before,io.observed(),full));','''        let wire=io.observed().skip(before.len() as int);
        assert(wire =~= header@+bytes@.take(n));
        assert(wire.take(4) =~= header@);
        assert(wire.skip(4) =~= io.observed().skip(before_body.len() as int));
        assert(io.log().skip(hist.len() as int) =~= seq![Call::Write(header@,header@,true),Call::Write(bytes@,wire.skip(4),body_ok)]);
        assert(extension(before,io.observed(),full));'''),
     ('    if !io.flush() { return Err(Error::Io); }','''    if !io.flush() {
        assert(io.log().skip(hist.len() as int) =~= seq![Call::Write(header@,header@,true),Call::Write(bytes@,bytes@,true),Call::Flush(false)]);
        return Err(Error::Io);
    }
    assert(io.log().skip(hist.len() as int) =~= seq![Call::Write(header@,header@,true),Call::Write(bytes@,bytes@,true),Call::Flush(true)]);''')])
    s=section(s,'pub fn write_frame','/// Append one approved',[
     ('    if bytes.len()==0', '    assert(hist.take(hist.len() as int) =~= hist);\n    if bytes.len()==0'),
     ('            assert(io.observed().skip(before.len()', '            assert(io.log().take(hist.len() as int) =~= hist);\n            assert(io.observed().skip(before.len()'),
     ('        let wire=io.observed().skip', '        assert(io.log().take(hist.len() as int) =~= hist);\n        let wire=io.observed().skip'),
     ('    if !io.flush() {\n        assert', '    if !io.flush() {\n        assert(io.log().take(hist.len() as int) =~= hist);\n        assert'),
     ('    Ok(())','    assert(io.log().take(hist.len() as int) =~= hist);\n    Ok(())')])
    s=section(s,'pub fn write_frame','/// Append one approved',[
     ('    if !io.flush()', """    assert(io.observed().skip(before_body.len() as int) =~= bytes@);
    assert(io.observed().skip(before.len() as int) =~= full);
    assert(io.log() =~= hist+seq![Call::Write(header@,header@,true),Call::Write(bytes@,bytes@,true)]);
    if !io.flush()""")])
    return s


# Strengthen actual production call sites. All added history work is ghost.
def annotate_service(s):
    s=section(s,'pub fn read_frame','pub fn write_frame',[
        ('    ensures read_outcome','''    ensures final(io).log().len()<=old(io).log().len()+2,
            result matches Ok(n) ==> final(io).log()==old(io).log()+complete_read(final(bytes)@.take(n as int)),
            read_outcome'''),
        ('        if ok { assert(frame_read', '''        if ok {
            assert(header@==offer::word_bytes(n as u32));
            assert(io.log() =~= history+complete_read(bytes@.take(n as int)));
        }
        if ok { assert(frame_read''')])
    s=section(s,'fn emit<I:','pub proof fn append_trace',[
        ('    ensures report.events', '''    ensures prefix_calls(old(io).log(),final(io).log()),
            final(io).log().len()<=old(io).log().len()+3,
            writes(bytes@,final(io).observed().skip(old(io).observed().len() as int),maximum as nat,report.result,final(io).log().skip(old(io).log().len() as int)),
            report.result.is_ok() ==> final(io).log()==old(io).log()+committed(bytes@),
            report.events'''),
        ('    let ghost middle=', '    let ghost history=io.log();\n    let ghost middle='),
        ('    proof { append_trace','''    proof {
        let ops=io.log().skip(history.len() as int);
        let extension=io.observed().skip(middle.len() as int);
        assert(ops.len()<=3);
        assert(io.log() =~= history+ops);
        if result.is_ok() {
            completed_write(bytes@,extension,maximum as nat,ops);
            assert(io.log() =~= history+committed(bytes@));
        }
        append_trace''')])
    # The first ten calls are the completed challenge, offer, first flight
    # and second flight, with no call for a handoff signal or extra flush.
    intro='''    ensures ({
        let ops=final(io).log().skip(old(io).log().len() as int);
        ops.len()>10 ==> service_trace::<P,ServerTransport<P>>(maximum_request,maximum_response,ops,report.events@,report.result)
    }), final(handler)'''
    part=s[s.index('pub fn serve<I:Io,P:'):s.index('pub type ClientTransport')]
    # Keep the existing provenance judgment and separately verify the I/O
    # projection. The checker compares the erased bodies of both to stock.
    original = part
    part = once(part, 'pub fn serve<I:', 'pub fn serve_projected<I:')
    part = '#[verifier::spinoff_prover]\n#[verifier::rlimit(18)]\n' + part
    part=once(part,'    ensures final(handler)',intro)
    part=once(part,'    let ghost base=io.observed();','''    hide(fits);hide(explained);hide(stopped);hide(writes);hide(confirmed);hide(reads);hide(receipt_result);
    let ghost history=io.log();
    let ghost base=io.observed();''')
    start = part.index('}), final(handler).ready()') + len('}),')
    part = part[:start] + part[part.index('\n{\n',start):]
    i=part.index('    let count=match read_frame')
    pre,tail=part[:i],part[i:]
    pre+='''
    let ghost at_cut=io.log();
    let ghost request_base=io.received();
    let ghost output_base=io.observed();
    proof {
        assert(challenge@.take(32) =~= challenge@);
        assert(io.log() =~= history+handshake_calls(challenge@,events[0].bytes(),first@.take(first_len as int),events[1].bytes()));
    }
'''
    # Keep the original returned errors at each exit.
    tail=once(tail,'    let count=match read_frame(io,incoming,61440+26) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };','''    let read=read_frame(io,incoming,61440+26);
    let ghost request_wire=io.received().skip(request_base.len() as int);
    let ghost ops=io.log().skip(history.len() as int);
    let ghost request_end=io.received();
    let ghost request_calls=io.log();
    proof {
        assert(ops.take(10) =~= handshake_calls(challenge@,events[0].bytes(),first@.take(first_len as int),events[1].bytes()));
        assert(io.log().skip(at_cut.len() as int) =~= reads(request_wire,incoming@.len(),61466,read));
        read_back(request_wire,incoming@.len(),61466,read,io.log().skip(at_cut.len() as int));
        assert(ops.skip(10) =~= request_ops(request_wire));
    }
    let count=match read { Ok(n)=>n,Err(e)=>{
        proof { no_output::<P>(maximum_request,maximum_response,ops.skip(10),Err(e),request_wire,read); }
        return Report {result:Err(e),events:Ghost(events)};
    } };''')
    a='if count<25 || count>maximum_request as usize+25 { return'
    tail=once(tail,a,a[:-len('return')]+'''proof {no_output::<P>(maximum_request,maximum_response,ops.skip(10),Err(Error::Protocol),request_wire,read);} return''')
    tail=once(tail,'Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},','''Err(e)=>{
            proof {no_output::<P>(maximum_request,maximum_response,ops.skip(10),Err(Error::Channel(e)),request_wire,read);}
            return Report {result:Err(Error::Channel(e)),events:Ghost(events)};
        },''')
    # All reached response attempts come from the original encrypted event.
    before_write='''    let ghost tail=io.log().skip(request_calls.len() as int);
    let ghost delivered=io.observed().skip(output_base.len() as int);
    proof {
        assert(io.log().skip(history.len() as int).take(10) =~= ops.take(10));
        assert(io.log().skip(history.len() as int).skip(10) =~= request_ops(request_wire)+tail);
    }
'''
    a='    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }'
    tail=once(tail,a,before_write+'''    if let Err(e)=emitted.result {
        proof {failed_output::<P>(maximum_request,maximum_response,io.log().skip(history.len() as int).skip(10),
            Err(e),request_wire,ciphertext,delivered,tail);}
        return Report {result:Err(e),events:Ghost(events)};
    }''')
    a='    let received=match read_frame(io,&mut receipt,32) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };'
    tail=once(tail,a,'''    let rr=read_frame(io,&mut receipt,32);
    let ghost rc=io.received().skip(request_end.len() as int);
    let ghost post=io.log().skip(history.len() as int).skip(10);
    let ghost confirm=committed(ciphertext)+reads(rc,32,32,rr);
    proof {
        assert(io.log().skip(history.len() as int).take(10) =~= ops.take(10));
        assert(post =~= request_ops(request_wire)+confirm);
    }
    let received=match rr { Ok(n)=>n,Err(e)=>{
        proof {reveal(receipt_result); finished_output::<P>(maximum_request,maximum_response,post,Err(e),request_wire,ciphertext,rc,confirm);}
        return Report {result:Err(e),events:Ghost(events)};
    } };''')
    a='    if received!=32 || !crate::same_digest(&receipt,&digest) { return Report {result:Err(Error::Protocol),events:Ghost(events)}; }'
    tail=once(tail,a,'''    proof {
        assert(rc =~= frame(receipt@.take(received as int)));
        if received==32 {
            assert(receipt@.take(32) =~= receipt@);
            assert(rc.skip(4) =~= receipt@);
            assert(frame(digest@).skip(4) =~= digest@);
        }
    }
    if received!=32 || !crate::same_digest(&receipt,&digest) {
        proof {reveal(receipt_result); finished_output::<P>(maximum_request,maximum_response,post,Err(Error::Protocol),request_wire,ciphertext,rc,confirm);}
        return Report {result:Err(Error::Protocol),events:Ghost(events)};
    }
    proof {reveal(receipt_result); finished_output::<P>(maximum_request,maximum_response,post,Ok(()),request_wire,ciphertext,rc,confirm);}''')
    for status in ('Err(e)', 'Err(Error::Protocol)', 'Err(Error::Channel(e))', 'Ok(())'):
        report = 'Report {result:'+status+',events:Ghost(events)}'
        evidence = ('proof {service_result::<P,ServerTransport<P>>(maximum_request,maximum_response,'
                    'io.log().skip(history.len() as int),events,'+status+',challenge@,first@.take(first_len as int));}')
        tail = tail.replace('return '+report, evidence+' return '+report)
        if status == 'Ok(())':
            tail = once(tail,report,evidence+'\n    '+report)
    return s[:s.index('pub fn serve<I:Io,P:')]+original+pre+tail+s[s.index('pub type ClientTransport'):]


def annotate_stream(x):
    x=once(x,'pub struct Checked<S: Raw> { inner: S }','pub struct Checked<S: Raw> { inner: S, history:Ghost<effects::Calls> }')
    x=once(x,'{ Self { inner } }','{ Self { inner,history:Ghost(Seq::empty()) } }')
    x=once(x,'impl<S: Raw> effects::Io for Checked<S> {','impl<S: Raw> effects::Io for Checked<S> {\n    closed spec fn log(&self)->effects::Calls {self.history@}')
    for name,kind in [('read_exact','Read'),('write_all','Write')]:
        call=f'{name}(&mut self.inner, bytes)'
        data='received' if kind=='Read' else 'observed'
        first='bytes@.len()' if kind=='Read' else 'bytes@'
        x=once(x,'{ '+call+' }','{ let ghost pos=self.'+data+'().len(); let ok='+call+'; self.history=Ghost(self.history@.push(effects::Call::'+kind+'('+first+',self.'+data+'().skip(pos as int),ok))); ok }')
    x=once(x,'{ self.inner.flush_once() }','{ let ok=self.inner.flush_once(); self.history=Ghost(self.history@.push(effects::Call::Flush(ok))); ok }')
    return x

def annotate_prelude(s):
    return section(s,'pub fn respond<I:', '// Inside the measured_prelude module', [
        ('Ok(e) => report.events@.len()==2', '''Ok(e) => ({
                let input=final(io).received().skip(old(io).received().len() as int);
                final(io).log()==old(io).log()+handshake_calls(input.skip(4).take(32),report.events@[0].bytes(),
                    e.state().transcript()[0],report.events@[1].bytes())
            }) && report.events@.len()==2'''),
        ('    let ghost initial_input=', '    let ghost history=io.log();\n    let ghost initial_input='),
        ('    Report{result:Ok(Established', '''    proof {
        let w=io.received().skip(initial_input.len() as int);
        assert(w.skip(4).take(32) =~= challenge@);
        assert(io.log() =~= history+handshake_calls(challenge@,events[0].bytes(),transport.transcript()[0],events[1].bytes()));
    }
    Report{result:Ok(Established''')
    ])


def stage(work):
    path, _, _, prefix = epoch.stage(work)
    source = annotate_prelude(annotate_service(annotate_frames(path.read_text())))
    if not source.endswith("\n}\n"):
        raise ValueError("unrecognized measured module boundary")
    path.write_text(source[:-2] + (HERE/"retained_wire.rs.in").read_text() + "}\n")
    stream = work/"src/stream.rs"
    stream.write_text(annotate_stream(stream.read_text()))
    noise = work/"src/noise_nk.rs"
    noise.write_text(section(noise.read_text(), 'pub fn open_once','pub fn seal_once', [
        ('        ensures final(self).session()', """        ensures (result.is_ok() <==> !old(self).failed() && !old(self).receive_used()
            && 16<=ciphertext.len()<=65535 && old(plaintext).len()>=ciphertext.len()-16
            && old(self).incoming(ciphertext@).is_some()),
            result matches Ok(n) ==> !final(self).failed() && n==ciphertext.len()-16,
            final(self).session()"""),
    ]))
    carry_fresh_transport(work,path)
    return path, prefix


def carry_fresh_transport(work, effects):
    # The generic handshake exposes this predicate only on the transport it
    # actually returns. The selected implementation proves both flags and poison.
    handshake = work/"src/handshake.rs"
    source = once(handshake.read_text(),"    type Transport: Transport;",
                  "    type Transport: Transport;\n    spec fn unused_transport(t:Self::Transport)->bool;")
    source = section(source,"    fn into_transport","pub fn initiate",[
        ("Some(t) => t.session()", "Some(t) => Self::unused_transport(t) && t.session()")])
    source = section(source,"pub fn finish_server","/// Matching session identity",[
        ("Some(t) => t.session()", "Some(t) => H::unused_transport(t) && t.session()")])
    handshake.write_text(source)
    server = work/"src/server.rs"
    server.write_text(once(server.read_text(),"Some((t,q,r))=>t.session()",
                           "Some((t,q,r))=>H::unused_transport(t) && t.session()"))
    noise = work/"src/noise_nk.rs"
    source = noise.read_text()
    flags = "!c.failed() && !c.receive_used() && !c.send_used()"
    for a,b in [("pub fn finish_initiator","pub struct Responder"),("pub fn finish_responder","enum Stage")]:
        source = section(source,a,b,[("Some(c)=>c.session()",f"Some(c)=>{flags} && c.session()")])
    source = once(source, "    type Transport=Channel<P>;",
                  f"    type Transport=Channel<P>;\n    open spec fn unused_transport(c:Channel<P>)->bool {{ {flags} }}")
    source = section(source,'impl<P:Primitives> Crypto for Handshake<P>', 'closed spec fn transcript(&self)', [
        ("Stage::PendingResponder(c,second) => if self.endpoint", "Stage::PendingResponder(c,second) => if Self::unused_transport(c) && self.endpoint"),
        ("Stage::Established(c) => if c.session()", "Stage::Established(c) => if Self::unused_transport(c) && c.session()")])
    noise.write_text(source)
    effects.write_text(section(effects.read_text(),"pub fn respond<I:","// Inside the measured_prelude module", [
        ("Ok(e) => ({", "Ok(e) => P::Handshake::unused_transport(e.state()) && ({")]))
