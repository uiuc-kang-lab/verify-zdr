#!/usr/bin/env python3
"""Verify the original connect and request call sequences with one ghost frame journal."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=HERE.parent/'packaged-offer'
PACKED_PIN='8651e7a32f0e730069855a45589d37f35557af55c0c0f97b6500ad1f084d17ea'
spec=importlib.util.spec_from_file_location('seven_frame_parent',PARENT/'check.py')
prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
once=prior.fields.once
sha=prior.fields.sha
BOUNDARY=ROOT/'tee/boundary/src'
CONNECT_PROOF='''
        let d=io.frames().skip(history.len() as int);
        assert(d =~= seq![Frame::Send(nonce@),Frame::Receive(encoded),Frame::Send(first@),Frame::Receive(second@.take(length as int))]);
        assert(io.frames() =~= history+d);
        assert(connected::<P>(d,expected,nonce,c));
'''
REQUEST_PROOF='''
    proof{
        let d=io.frames().skip(history.len() as int);
        let cipher=encrypted@.take((body.len()+25) as int);let response=incoming@.take(n as int);
        assert(d =~= seq![Frame::Send(cipher),Frame::Receive(response),Frame::Send(digest@)]);
        assert(io.frames() =~= history+d);assert(record@.skip(9) =~= body@);
        assert(before.outgoing(cipher,record@));assert(response_state.incoming(response)==Some(plaintext@.take(n-16)));
        assert(d[0].data().len()==body.len()+25 && d[1].data().len()==n && d[2]==Frame::Send(D::digest(d[1].data())@));
        assert(10<=n-16<=plaintext.len());assert(code==plaintext@[9]);
        assert(crate::records::response_valid(plaintext@.take(n-16),id@,session.approval().max_response as usize));
        assert(before==session.transport() && response_state.session()==before.session() && response_state.transcript()==before.transcript());
        assert(exists|req:Seq<u8>|#[trigger]session.transport().outgoing(d[0].data(),req) && req.skip(9)==body@ && req.subrange(1,9)==id@);
        assert(exists|state:T|state.session()==before.session() && state.transcript()==before.transcript()
            && #[trigger]state.incoming(d[1].data())==Some(plaintext@.take(n-16)));
        assert(requested::<T,D>(d,session,id,body@,plaintext@,code,(n-16) as usize));
    }
'''
CONTRACT_CONNECT='''
    ensures match report.result{Ok(c)=>{
        let d=final(io).frames().skip(old(io).frames().len() as int);
        &&& final(io).frames()==old(io).frames()+d && connected::<P>(d,expected,nonce,c)
        &&& final(io).observed()==(old(io).observed()+frame(d[0].data()))+frame(d[2].data())
        &&& final(io).received()==(old(io).received()+frame(d[1].data()))+frame(d[3].data())
    },Err(_)=>true},
'''
CONTRACT_REQUEST='''
    requires session.valid(),
    ensures match report.result{Ok((code,n))=>{
        let d=final(io).frames().skip(old(io).frames().len() as int);
        &&& final(io).frames()==old(io).frames()+d && requested::<T,D>(d,session,id,body@,final(plaintext)@,code,n)
        &&& final(io).observed()==(old(io).observed()+frame(d[0].data()))+frame(d[2].data())
        &&& final(io).received()==old(io).received()+frame(d[1].data())
    },Err(_)=>true},
'''
def stage(w):
    if sha(PARENT/'evidence.json')!=PACKED_PIN:raise ValueError('different packed release')
    entry=prior.stage(w);p=entry.parent
    artifact=json.loads((PARENT/'evidence.json').read_text())
    for name,expected in artifact['staged_modules_sha256'].items():
        if sha(p/name)!=expected:raise ValueError('different staged module '+name)
    ep=p/'effects.rs';text=ep.read_text()
    if text!=(BOUNDARY/'effects.rs').read_text():raise ValueError('different effects source')
    cp=p/'client.rs';client=cp.read_text()
    client=once(client,'&& c.transport().transcript()==seq![self.first(),second@],','&& second.len()==48 && c.transport().transcript()==seq![self.first(),second@],')
    client=once(client,'ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),',
                'ensures result.first()==first, approval_matches::<P>(expected,encoded,nonce,result.approval()),')
    cp.write_text(client)
    connect=text[text.index('pub fn connect<I:Io,'):text.index('\npub trait Hash')]
    request=text[text.index('pub fn request<I:Io,'):text.rindex('\n}')]
    def body(s,contract):
        i=s.index('\n{\n');prefix=s[:s.index('\n    requires') if '\n    requires' in s[:i] else s.index('\n    ensures')]
        prefix=once(prefix,'io:&mut I','io:&mut Journal<I>')
        return prefix+contract+s[i:].replace('let ghost base=io.observed();','let ghost history=io.frames();let ghost base=io.observed();',1)
    connect=body(connect,CONTRACT_CONNECT)
    connect=once(connect,'Some(c)=>Report {result:Ok(c),events:Ghost(events)},',
        'Some(c)=>{proof{'+CONNECT_PROOF+'} Report {result:Ok(c),events:Ghost(events)}},')
    request=body(request,CONTRACT_REQUEST)
    last='    Report {result:Ok((code,n-16)),events:Ghost(events)}'
    request=once(request,last,REQUEST_PROOF+last)
    module=(HERE/'frames.rs').read_text().replace('// SOURCE_CONNECT',connect).replace('// SOURCE_REQUEST',request)
    (p/'client_session_frames.rs').write_text(module)
    with ep.open('a') as f:f.write('\n#[path="client_session_frames.rs"] pub mod client_session_frames;\n')
    return entry

RELAY=HERE.parent/'noise-packets/native_relay_evidence.json'
NATIVE_PIN='be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee'
MODEL=HERE.parent/'model-decoder/interleaved_model_answers_evidence.json'
PROTO=ROOT/'tee/nitro/src/protocol.rs'
CLIENT=ROOT/'tee/nitro/src/bin/client.rs'
CHANNEL=ROOT/'tee/src/channel.rs'
CONF=ROOT/'tee/nitro/src/config.rs'
from session_frames import check_lengths, PHASES, DIRECTIONS

def source_bindings():
    def flat(x):return ''.join(x.split())
    text=flat(PROTO.read_text());cli=flat(CLIENT.read_text())
    def sequential(doc,parts):
        at=0
        for part in map(flat,parts):
            at=doc.index(part,at)+len(part)
    sequential(cli,('TcpStream::connect(&args[2])?', 'protocol::connect_nitro(&mut stream,','let input = read_prompt(',
        'protocol::encode_request(std::str::from_utf8(&input)?, tokens)', 'protocol::request(&mut stream, session, &body)?',
        'release_response(response.status(), response.body(),','unbuffered(&std::io::stdout())'))
    sequential(text,('pub fn connect_nitro(', 'ClientStart::new(resolver)', 'authority:crate::verify::NativeVerifier,noise:confined_tee::channel::noise_initiator(resolver)',
        'connect_with(stream,policy,nonce,primitives)', 'fn connect_with<', 'effects::connect(&mut Checked::new(StreamIo(stream)),&mut primitives,expected,&nonce,&mut offer)',
        'pub fn request(', 'let session=session.into_established();','effects::request::<_,_,ReceiptHash>(&mut Checked::new(StreamIo(stream)),session,&[0;8],body,',
        'exact.as_mut_slice().copy_from_slice(&plaintext.as_slice()[..n]);','Response::from_adapter_parts(exact,code)'))
    sequential(text,('pub fn encode_request(', 'if text.len() > MAX_INPUT || tokens == 0 || tokens > MAX_NEW_TOKENS',
        'body.extend_from_slice(b"ZNR1");','body.extend_from_slice(&(tokens as u32).to_be_bytes());', 'body.extend_from_slice(text.as_bytes());'))
    sequential(flat((BOUNDARY/'stream.rs').read_text()),('pub fn new(inner: S)', 'checked.observed() == inner.observed(), checked.received() == inner.received()'))
    sequential(text,('impl effects::Hash for ReceiptHash','fn sha256(bytes:&[u8])->[u8;32] { Sha256::digest(bytes).into() }'))
    sequential(flat(CHANNEL.read_text()),('pub fn from_adapter_parts(', '0=>ResponseStatus::Complete', 'pub fn body(&self) -> &[u8]',
        '&self.storage.as_slice()[RESPONSE_HEADER..]'))
    sequential(cli,('fn release_response','authorize(status == ResponseStatus::Complete, body)', '.write_to(&mut ClientOutput(open()?))'))
    if not all(flat(t) in flat(CONF.read_text()) for t in ('MAX_INPUT: usize = 16 * 1024','MAX_OUTPUT: usize = 60 * 1024',
        'MAX_NEW_TOKENS: usize = 256','max_request_bytes: (MAX_INPUT + 8) as u32','max_response_bytes: MAX_OUTPUT as u32')):
        raise ValueError('different concrete client limits')

def fixtures():
    if sha(RELAY)!=NATIVE_PIN:raise ValueError('different selected native relay evidence')
    binding=json.loads(RELAY.read_text());name=str(MODEL.relative_to(ROOT))
    if sha(MODEL)!=binding['input_sha256'][name]:raise ValueError('different honest native model fixture')
    raw=json.loads(MODEL.read_text());schedule=raw['schedules']['max']['model-answer']
    for k,v in binding['native_image_sha256'].items():
        if raw[k]!=v:raise ValueError('different qualified native images')
    prompt=b'What is 2 + 2?';answer=b'2 + 2 = 4.'
    peers={}
    for profile,peer in schedule['peers'].items():
        records=[r for r in schedule['relay'] if r.get('read')==profile]
        if [r['phase'] for r in records]!=list(PHASES[2:]):raise ValueError('different native suffix chronology')
        frames=[bytes.fromhex(r['frame']) for r in records]
        sizes=[int.from_bytes(f[:4],'big') for f in frames]
        if any(len(f)!=s+4 or hashlib.sha256(f).hexdigest()!=peer['frame_sha256'][phase]
               for f,s,phase in zip(frames,sizes,PHASES[2:],strict=True)):raise ValueError('different recorded native frames')
        if (sizes!=[48,48,33+len(prompt),26+len(answer),32] or
                hashlib.sha256(frames[3][4:]).digest()!=frames[4][4:] or peer['client_private_status']!=0 or
                bytes.fromhex(peer['private_response_hex'])!=bytes([2])+bytes(9)+answer):
            raise ValueError('different completed native model response or receipt')
        peers[profile]={'suffix_payload_lengths':sizes,'frame_sha256':peer['frame_sha256'],
                        'outbound_suffix_wire_bytes':sum(len(frames[i]) for i in (0,2,4)),
                        'inbound_suffix_wire_bytes':sum(len(frames[i]) for i in (1,3))}
        if peers[profile]['outbound_suffix_wire_bytes']!=peer['client_socket_bytes']['sendto'] or peers[profile]['inbound_suffix_wire_bytes']!=peer['client_socket_bytes']['recvfrom']:
            raise ValueError('different native same-peer stream totals')
    valid=0
    for o in (177,16560):
        for p in (0,14,16384):
            for r in (0,10,61440):
                ns=(32,o,48,48,p+33,r+26,32)
                if check_lengths(ns,p,r)!=ns:raise ValueError('length specialization mismatch')
                valid+=1
    base=[32,200,48,48,47,36,32];bad={}
    for label,idx,new in [('challenge',0,31),('offer_low',1,176),('offer_high',1,16561),('first',2,47),('second',3,49),
                          ('request',4,46),('response',5,37),('receipt',6,0),('boolean_length',4,True)]:
        row=base.copy();row[idx]=new;bad[label]=(row,14,10)
    bad.update(missing_receipt=(base[:-1],14,10),prompt_byte_count=(base,15,10),output_byte_count=(base,14,11),
               prompt_cap=(base,16385,10),output_cap=(base,14,61441),bool_output=(base,14,True))
    for label,params in bad.items():
        try:check_lengths(*params)
        except ValueError:continue
        raise ValueError('accepted length error '+label)
    return {'native_completed_suffixes':peers,'checked_public_length_cases':valid,'rejected_shapes':sorted(bad),
            'native_prefix_scope':'The five recorded frames begin at the approved handshake state. The native fixture supplies no challenge or offer capture.'}
CONTROLS=(
    ('log_peer_receive_as_client_send','read_frame','io.log@.push(Frame::Receive(bytes@.take(n as int)))',
        'io.log@.push(Frame::Send(bytes@.take(n as int)))'),
    ('ignore_receipt_flush_failure','request','if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n\n    proof{',
        'if let Err(_e)=emitted.result { }\n\n    proof{'),
    ('digest_response_header_instead_of_ciphertext','request','D::sha256(&incoming[..n])','D::sha256(&incoming[..4])'),
    ('hash_unconsumed_response_capacity','request','D::sha256(&incoming[..n])','D::sha256(incoming)'),
    ('authenticate_another_nonce','connect','client::approve(primitives,expected,nonce,&offer_buffer[..length],&mut first)',
        'client::approve(primitives,expected,&[0u8;32],&offer_buffer[..length],&mut first)'),
    ('skip_public_offer_byte','offer_projection','of.subrange(8,40)==a.key@','of.subrange(9,41)==a.key@'),
    ('omit_private_record_header','exchange','h[5].data().len()==26+r','h[5].data().len()==16+r'),
    ('swap_wire_directions','exchange','i==0 || i==2 || i==4 || i==6','i==0 || i==2 || i==4 || i==5'),
    ('attribute_receipt_to_adjacent_stream_offset','positions','tx.subrange(x+125+p,x+161+p)==frame(h[6].data())',
        'tx.subrange(x+124+p,x+160+p)==frame(h[6].data())'),
)
def verify(w,v):
    prior.selected_parents(v);source_bindings();f=fixtures();root=stage(w);module=root.with_name('client_session_frames.rs')
    args=[v,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','60']
    count=prior.fields.strict([*args,'--no-cheating',root],w);src=module.read_text();negative={}
    for label,fn,old,new in CONTROLS:
        if src.count(old)!=1:raise ValueError('ambiguous control '+label)
        module.write_text(src.replace(old,new))
        try:code,log=prior.fields.capture([*args,'--verify-only-module','effects::client_session_frames','--verify-function','*'+fn,root],w,ok=False)
        finally:module.write_text(src)
        errors=re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$',log,re.M)
        if not code or not errors or module.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'error\[E|rlimit|time.?out|resource limit|internal error',log,re.I):
            raise ValueError('failed intended semantic control '+label+'\n'+log)
        negative[label]=sorted(set(errors))
    pp=json.loads((PARENT/'evidence.json').read_text())
    if count<=pp['strict_joined_boundary']:raise ValueError('new journal not checked')
    names=(Path(__file__).resolve(),HERE/'frames.rs',HERE/'session_frames.py',HERE/'README.md',PARENT/'check.py',PROTO,CLIENT,CHANNEL,CONF,
           BOUNDARY/'effects.rs',BOUNDARY/'client.rs',BOUNDARY/'offer.rs',BOUNDARY/'handshake.rs',BOUNDARY/'records.rs',BOUNDARY/'stdout.rs',BOUNDARY/'stream.rs',MODEL,
           HERE.parent/'model-decoder/check_interleaved_peers.py')
    return {'parents_sha256':{str((PARENT/'evidence.json').relative_to(ROOT)):PACKED_PIN,str(RELAY.relative_to(ROOT)):NATIVE_PIN},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in names},'tools_sha256':pp['tools_sha256'],
            'staged_modules_sha256':{n:sha(root.with_name(n)) for n in ('client.rs','effects.rs','client_session_frames.rs')},
            'strict_joined_boundary':count,'semantic_controls':negative,'archive_shapes':f,'directions':list(DIRECTIONS),'phases':list(PHASES)}
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'));a=ap.parse_args()
    if not a.verus:ap.error('supply the pinned Verus executable')
    with tempfile.TemporaryDirectory(prefix='client-seven-frames-') as d:
        print(json.dumps(verify(Path(d),a.verus.resolve()),indent=2,sort_keys=True))
