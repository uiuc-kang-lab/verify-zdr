"""Replay issued-channel application traffic with the original scheduled length grant."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
FLIGHT='proof/issued-responder-flight/evidence.json'
DUMMY='proof/ideal-attestation/dummy-epoch-evidence.json'
SCHED='proof/ideal-attestation/scheduled_ideal_release_evidence.json'
PARENTS={FLIGHT:'16bbb4ec2ad9ea6a09304750da040f9c53c86f309eef48837571c1fb480c0bcf',
         DUMMY:'dec4f8613445141cad3ff64ee0e63c622391efec8e29fafbd25e9f7406dd461e',
         SCHED:'45e39f1a62edc562acaf1ab9bbb5441737830aa23ada279786e4b0f054c28577'}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def checked(text,old,new):
    if text.count(old)!=1:raise ValueError('changed source site '+old[:80])
    return text.replace(old,new)

def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod

def stage(root,w,v):
    for k,d in PARENTS.items():
        if sha(root/k)!=d:raise ValueError('changed parent '+k)
        for src,pin in json.loads((root/k).read_bytes())['inputs_sha256'].items():
            if sha(root/src)!=pin:raise ValueError('changed source '+src)
    flight=load((root/FLIGHT).with_name('check.py'),'issued_flight')
    entry,_=flight.stage(root,w,v);src=entry.parent
    baseline=json.loads((root/FLIGHT).read_bytes())
    if {p.name:sha(p) for p in src.glob('*.rs')}!=baseline['staged_sha256']:raise ValueError('changed issued flight stage')
    ideal=(root/SCHED).parent
    sys.path.insert(0,str(ideal))
    schedule=load(ideal/'check_scheduled_ideal_release.py','original_scheduled_release')
    site=w/'scheduled';site.mkdir()
    original_boundary,producer,source=schedule.stage(site)
    srec=json.loads((root/SCHED).read_bytes())
    if schedule.ideal.tree(source.parent)!=srec['staged_scheduler'] or schedule.ideal.tree(producer.parent)!=srec['staged_producer']:
        raise ValueError('different original scheduler or length permit')
    # The full genuinely independent application scheduler is compiled in its own crate.
    # Import only the public register/write/permit part of the producer. Its private
    # inference delivery functions do not participate in the dummy wire transition.
    text=producer.with_name('scheduled_ideal_release.rs').read_text()
    public=text[text.index('pub type Address='):text.index("pub struct Private<'r,")]
    imports=text[text.index('use scheduled_source::{'):text.index('extern crate alloc;')]
    tail=text[text.index('#[cfg(not(verus_keep_ghost))]'):]
    module=('use vstd::prelude::*; use core::marker::PhantomData; use alloc::vec::Vec; use crate::composition::Transport;\n'+imports+
            '\nverus! {\n'+public+'}\n'+tail+'\n'+(HERE/'scheduled.rs').read_text())
    (src/'issued_schedule.rs').write_text(module)
    entry.write_text(entry.read_text()+'\nextern crate scheduled_source;\npub mod issued_schedule; pub mod length_dummy;\n')

    noise=root/'proof/noise-packets'
    sys.path.insert(0,str(noise))
    sg=load(noise/'check_dummy_game.py','issued_packet_contract')
    nk=src/'noise_nk.rs';nk.write_text(sg.strengthen(nk.read_text()))
    raw=(noise/'length_dummy.rs').read_text()
    (src/'length_dummy.rs').write_text(raw.replace('use confined_boundary::','use crate::')
        .replace('use vstd::prelude::*;','use alloc::vec::Vec;\nuse vstd::prelude::*;'))
    # Reuse the original measured public flush log (erased) and its real Raw::flush_once source.
    measured=original_boundary.with_name('effects.rs').read_text()
    ep=src/'effects.rs';initial=ep.read_text()
    def segment(t,begin,end):
        return t[t.index(begin):t.index(end,t.index(begin))]
    for begin,end in [('pub trait Io {','#[derive(Clone,Copy,PartialEq,Eq)]'),
                      ('pub fn read_frame<I:Io>','pub fn write_frame<I:Io>')]:
        initial=checked(initial,segment(initial,begin,end),segment(measured,begin,end))
    ep.write_text(initial)
    (src/'stream.rs').write_bytes(original_boundary.with_name('stream.rs').read_bytes())
    dummy=(ideal/'dummy_epoch.rs.in').read_text()
    start=dummy.index('pub fn answer<')
    body=dummy[start:dummy.index('\n}\n}',start)+2]
    receipt=checked(body,'pub fn answer<I:Io,C:Primitives>','pub fn answer_ciphertext<I:Io,C:Primitives>')
    receipt=checked(receipt,'Result<(),Error>','Result<alloc::vec::Vec<u8>,Error>')
    receipt=checked(receipt,'        result is Ok ==> final(io).observed()', '        final(io).flushed()==if result.is_ok() {old(io).flushed().push(final(io).observed())} else {old(io).flushed()},\n        result matches Ok(ct) ==> ct@==response(ready,body as nat).skip(4) && ct.len()==body+26,\n        result is Ok ==> final(io).observed()')
    receipt=checked(receipt,'    Ok(())','''    proof {assert(framed@[4..] =~= full.skip(4));}
    let mut ct=alloc::vec::Vec::new();
    ct.extend_from_slice(&framed[4..]);
    Ok(ct)'''.replace('framed@[4..]','framed@.subrange(4,framed@.len() as int)'))
    make="""pub(crate) fn issued_ready<C:Primitives>(t:Channel<C>,request:u32,response:u32)->(out:Ready<C>)
        ensures out.channel()==t,out.limits()==(request,response),
    {Ready{established:Established{transport:t},request,response}}
"""
    dummy=checked(dummy,'// The only application input',make+'\n// The only application input')
    dummy=checked(dummy,body,body+'\n'+receipt)
    path=src/'effects.rs';text=path.read_text().rstrip()
    if not text.endswith('}\n}'):raise ValueError('measured prelude namespace changed')
    path.write_text(text[:-1]+dummy+'\n}\n')
    # Keep the two original values returned by the server finish.
    path=src/'bridge.rs';text=path.read_text()
    text=checked(text,'&&& self.server.valid() && self.server.encoded(self.offer@)','&&& self.server.request_limit()==c.request && self.server.response_limit()==c.response\n        &&& self.server.valid() && self.server.encoded(self.offer@)')
    text=checked(text,'self.server.valid() && c.context == self.id','self.server.request_limit()==c.request && self.server.response_limit()==c.response && self.server.valid() && c.context == self.id')
    text=checked(text,'struct Reply<P:Primitives> { stream:Stream,','struct Reply<P:Primitives> { request:u32, response:u32, stream:Stream,')
    text=checked(text,'    pub closed spec fn owner(&self) -> Route','    pub closed spec fn limits(&self)->(u32,u32) {(self.request,self.response)}\n    pub closed spec fn owner(&self) -> Route')
    text=checked(text,'&&& self.returned()==r && self.owner()', '&&& self.limits()==(c.request,c.response)\n        &&& self.returned()==r && self.owner()')
    text=checked(text,'let (transport,_,_) = h.server.finish','let (transport,request,response) = h.server.finish')
    text=checked(text,'Some(Reply{stream,transport,report:h.report})','Some(Reply{stream,transport,request,response,report:h.report})')
    text=checked(text,'old.owner()==new.owner() && old.wire()', 'old.limits()==new.limits() && old.owner()==new.owner() && old.wire()')
    path.write_text(text+'\n'+(HERE/'port.rs').read_text())
    path=src/'causal_participant.rs';text=path.read_text()
    text=checked(text,'pub(crate) fn address(&self)', '''pub(crate) fn position(&self)->(v:usize) ensures v==self.at() {self.flight.position()}
    pub(crate) proof fn width(&self) ensures self.wire().len()==52 {self.flight.frame_width();}
    pub(crate) fn address(&self)''');path.write_text(text)
    return entry,source

def execute(cmd,w):
    p=subprocess.run(cmd,cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800,
        env=os.environ|{'RUST_MIN_STACK':'67108864'})
    return p.returncode,p.stdout

def strict(cmd,w):
    rc,log=execute(cmd,w)
    success=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    if rc or not success or 'partial verification' in log:raise ValueError(log)
    return int(success[1])

def flags(v,w):
    return [v,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','60',
            '--import',f'scheduled_source={w}/scheduler.vir','--extern',f'scheduled_source={w}/libscheduled_source.rlib','--out-dir',w]

def scheduler(v,w,source):
    return strict([v,'--crate-name','scheduled_source','--crate-type','lib','--num-threads','1','--triggers-mode','silent',
        '--no-cheating','--compile','--export',w/'scheduler.vir','--out-dir',w,source],w)


MUTATIONS = {
    'swap_returned_limits': ('bridge', 'receive', 'transport,request,response,report:h.report',
                             'transport,request:response,response:request,report:h.report'),
    'waive_handshake_flush': ('bridge', 'commit', 'if !io.flush()', 'if false'),
    'ignore_issuer_context': ('bridge', 'commit', 'id:context,to_service:false', 'id:reply.stream.address().id,to_service:false'),
    'skip_authenticated_request_comparison': ('effects::measured_prelude::dummy_epoch', 'answer_ciphertext',
        'if !policy::same_bytes(&private[..length],expected.as_slice())', 'if false'),
    'waive_response_flush': ('effects::measured_prelude::dummy_epoch', 'answer_ciphertext', 'if !io.flush()', 'if false'),
    'include_wire_header_in_receipt': ('effects::measured_prelude::dummy_epoch', 'answer_ciphertext',
                                      'ct.extend_from_slice(&framed[4..]);','ct.extend_from_slice(framed);'),
    'spend_foreign_worker_permit': ('issued_schedule', 'answer', ' || permit.seat.worker!=seat.worker',''),
    'read_after_receipt_stop': ('issued_schedule', 'complete', 'if !read_receipt {','if false {'),
    'ignore_receipt_digest': ('bridge','receipt',' || !crate::same_digest(&receipt,&digest)',''),
}


def rejected(entry,w,v):
    result={}
    for name,(module,function,old,new) in MUTATIONS.items():
        path=entry.with_name(module.split('::')[0]+'.rs')
        source=path.read_text()
        m=re.search(r'pub(?:\(crate\))? fn '+function+r'(?:<|\()',source)
        if not m:raise ValueError('missing target '+function)
        after=re.search(r'\n\s*(?:pub(?:\(crate\))? )?(?:open spec |closed spec |proof )?fn ',source[m.end():])
        end=m.end()+after.start() if after else len(source)
        path.write_text(source[:m.start()]+checked(source[m.start():end],old,new)+source[end:])
        try:
            rc,log=execute([*flags(v,w),'--verify-only-module',module,'--verify-function','*'+function,entry],w)
        finally:
            path.write_text(source)
        first,last=(source.count('\n',0,pos)+1 for pos in (m.start(),end))
        places=[int(n) for n in re.findall(re.escape(path.name)+r':(\d+):',log)]
        if (not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M)
            or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
            or not any(first<=n<=last for n in places) or re.search(r'error\[E|internal error|resource limit|timed out',log,re.I)):
            raise ValueError(name+' did not fail at the claimed obligation: '+log)
        result[name]=module+'::'+function
        print('rejected '+name,file=sys.stderr,flush=True)
    return result


def privacy(w,v,rustc):
    defs='extern crate confined_boundary as b; use b::{effects::Io,noise_nk::Primitives,bridge::{Port,Awaiting}};\n'
    probe=w/'consumer.rs'
    args=[rustc,'--edition=2021','--crate-type','lib','--extern',f'confined_boundary={w}/libconfined_boundary.rlib',
        '--extern',f'vstd={v.parent}/libvstd.rlib','-L',f'dependency={w}','-L',f'dependency={v.parent}',probe]
    probe.write_text(defs+'fn stop<I:Io>(r:Awaiting<I>){drop(r.stop());}')
    rc,log=execute(args,w)
    if rc:raise ValueError(log)
    cases={
        'substitute_public_body_without_permit':('fn leak<C:Primitives,I:Io>(p:Port<C,I>){drop(p.answer(10));}','E0624','answer'),
        'extract_hidden_application_channel':('fn leak<C:Primitives,I:Io>(p:Port<C,I>){drop(p.ready);}','E0616','ready'),
        'extract_receipt_buffer':('fn leak<I:Io>(r:Awaiting<I>){drop(r.ciphertext);}','E0616','ciphertext'),
        'repeat_a_consumed_receipt':('fn twice<I:Io>(r:Awaiting<I>){drop(r.stop());drop(r.stop());}','E0382','moved'),
    }
    for name,(body,code,needle) in cases.items():
        probe.write_text(defs+body)
        rc,log=execute(args,w)
        if not rc or 'error['+code+']' not in log or needle not in log:
            raise ValueError(name+' gave an unexpected Rust result: '+log)
    return {name:code for name,(_,code,_) in cases.items()}


SCOPE=dict(entry='issued_schedule::advance', prior_flight_cursor=0, released_before_application=52,
    issuer_transport='original server::Started::finish returned channel and both approved limits',
    permission='Source::write -> Scheduler::write_with_header -> Board::header -> same branded Permit',
    positive_public_write_at_header_byte=4, one_shot_per_seat=True,
    request='retained receive key, nonce zero, empty AD, exact canonical synthetic request',
    response='retained send key, nonce zero, empty AD, canonical success record with permitted body',
    receipt='32-byte digest of the actually flushed response ciphertext excluding its four-byte header',
    receipt_hash_after_framed_read=True, complete_request_ciphertext_min=33, retained_ciphertext_limit=61466,
    stopped_before_receipt_reads_more=False, receipt_proves_sender_identity=False,
    producer_length_availability_assumed=True, board_generation_to_provisioned_reply_assumed=True, native_same_connection_assumed=True,
    deployment_law=None, native_attestation_measurements=0, ideal_issuer_granted=False)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1])
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp);v=a.verus.resolve()
        entry,original=stage(a.root.resolve(),w,v)
        scheduler_count=scheduler(v,w,original)
        print(f'original scheduler: {scheduler_count} strict',file=sys.stderr,flush=True)
        boundary_count=strict([*flags(v,w),'--no-cheating','--compile',entry],w)
        print(f'joined production source: {boundary_count} strict',file=sys.stderr,flush=True)
        controls=rejected(entry,w,v)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        prior=json.loads((a.root/FLIGHT).read_bytes())
        assert sha(rustc)==prior['rustc_sha256']
        compiler=privacy(w,v,rustc)
        local={f'proof/issued-responder-application/{n}':sha(HERE/n) for n in ('README.md','port.rs','scheduled.rs','check.py')}
        report=dict(schema='issued-responder-application-v1',parents_sha256=PARENTS,inputs_sha256=local,
            source_tree_sha256=prior['source_tree_sha256'],images=prior['images'],tools_sha256=prior['tools_sha256'],
            rustc_sha256=sha(rustc),strict_no_cheating={'original_source_scheduler':scheduler_count,'joined_boundary':boundary_count},
            staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},semantic_controls=controls,
            rust_visibility_controls=compiler,scope=SCOPE)
        print(json.dumps(report,sort_keys=True,indent=2))
