#!/usr/bin/env python3
"""Check actual scheduler record ports against the enrolled production Noise pair."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_resident_admission as resident
from check_application_scheduler import check_hash
from check_executable_observer import capture, sha, strict

HERE, ROOT = resident.HERE, resident.ROOT
PREVIOUS = HERE/'resident_admission_evidence.json'
ARTICLE = HERE/'real_record_oracle.rs'
HISTORY = HERE/'real_record_oracle_history.rs'
VECTORS = HERE/'real_record_oracle_vectors.rs'


def stage(work):
    check_hash(PREVIOUS, 'dc3f32405ebca6c12702415a2ed5f7443e0f32e569b2ad7094e88ad5e164bfb5')
    receipt=json.loads(PREVIOUS.read_bytes())
    for name, digest in receipt['inputs_sha256'].items():
        check_hash(ROOT/name, digest)
    boundary, scheduler = resident.stage(work)
    for path,digest in receipt['compiled_sources'].items():
        check_hash(boundary.parent/path,digest)
    for name,digest in receipt['scheduler_sources'].items():
        check_hash(scheduler.with_name(name),digest)
    with boundary.with_name('source_transport_handoff.rs').open('a') as dst:
        dst.write('\n'+(HERE/'real_record_oracle_pair.rs').read_text())
    # Observe the four actual source-channel counters after the validated response open,
    # immediately before the consumed pair leaves scope. The three production record calls and their inputs stay byte-identical.
    exchange=boundary.parent/'source_transport_handoff/exchange.rs'
    code=resident.once(exchange.read_text(),'pub plaintext: Vec<u8>, pub status:u8,',
                       'pub plaintext: Vec<u8>, pub status:u8, pub counters:Ghost<[u64;4]>,')
    code=resident.once(code,'            let request=seq![1u8]+id@+body@;',
                       '            let request=seq![1u8]+id@+body@;\n            &&& d.counters@ == [1u64,1u64,1u64,1u64]')
    code=resident.once(code,'        Ok(Delivery{request_cipher,response_cipher:emitted,plaintext,status})',
                       '''        let counts=[self.client.sending_nonce(),self.client.receiving_nonce(),self.server.sending_nonce(),self.server.receiving_nonce()];
        if counts[0]!=1 || counts[1]!=1 || counts[2]!=1 || counts[3]!=1 {return Err(Failure::Crypto);}
        assert(counts =~= [1u64,1u64,1u64,1u64]);
        Ok(Delivery{request_cipher,response_cipher:emitted,plaintext,status,counters:Ghost(counts)})''')
    exchange.write_text(code)
    history=scheduler.with_name('flight_history.rs')
    text=history.read_text()
    for before,after in [
        ('    public_firsts:Vec<(Call,FirstFlight)>,','    record_tape:Vec<(Call,In,Out)>,\n    public_firsts:Vec<(Call,FirstFlight)>,'),
        ('        &&& self.public_firsts@==self.outputs()', '        &&& self.record_tape@.len()==self.applications().len()\n        &&& forall|j:int|0<=j<self.record_tape@.len() ==> #[trigger] port_view(self.record_tape@[j])==port_view(self.applications()[j])\n        &&& self.public_firsts@==self.outputs()'),
        ('public_firsts:Vec::new(),', 'record_tape:Vec::new(),public_firsts:Vec::new(),'),
        ('        let output = self.game.apply(call, input);', '        let saved=retained_input(&input);\n        let output = self.game.apply(call, input);\n        let ghost old_tape=self.record_tape@;\n        self.record_tape.push((call,saved,retained_output(&output)));\n        assert forall|j:int|0<=j<self.record_tape@.len() implies #[trigger] port_view(self.record_tape@[j])==port_view(self.applications()[j]) by {if j<old_tape.len() {assert(port_view(old_tape[j])==port_view(prior[j]));}}'),
    ]:
        text=resident.once(text,before,after)
    history.write_text(text+'\n'+HISTORY.read_text())
    for name,cls,member in [('first_read_pool','ReadPool','history'),('flight_sessions','Sessions','readers')]:
        source=scheduler.with_name(name+'.rs')
        with source.open('a') as dest:
            dest.write(f'''\nverus! {{
impl<G:HandshakeOracle,P:PublicProjection> {cls}<G,P> {{
    pub(crate) fn record_at(&self,i:usize)->(row:Option<&(Call,In,Out)>)
        requires self.valid(),
        ensures row.is_some()==(i<self.applications().len()), row matches Some(r) ==> flight_stream::flight_history::port_view(*r)==flight_stream::flight_history::port_view(self.applications()[i as int]),
    {{self.{member}.record_at(i)}}
}}
}}
''')
    with scheduler.open('a') as dst:
        dst.write('\n'+ARTICLE.read_text())
    return boundary,scheduler


def verifier(work,verus):
    out=work/'build'
    out.mkdir(exist_ok=True)
    common=[verus,'--crate-type','lib','--no-cheating','--triggers-mode','silent','--num-threads','3','--out-dir',out]
    boundary=[*common,'--crate-name','confined_boundary','--compile','--export',out/'boundary.vir']
    scheduler=[*common,'--crate-name','application_scheduler','--import',f'confined_boundary={out}/boundary.vir',
               '--extern',f'confined_boundary={out}/libconfined_boundary.rlib']
    return boundary,scheduler


def erased(work,verus,boundary,scheduler):
    from check_flight_history import dependencies
    dst=work/'erased'
    dst.mkdir()
    lookup=['-L',f'dependency={verus.parent}','-L',f'dependency={dst}']
    def library(name,src,*extra):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',dst,*lookup,
                 '--extern',f'vstd={verus.parent}/libvstd.rlib',*extra,src],dst)
        return ['--extern',f'{name}={dst}/lib{name}.rlib']
    outer=library('confined_boundary',boundary)
    driver=library('application_scheduler',scheduler,*outer)
    dummy=library('length_dummy',HERE/'length_dummy.rs',*outer)
    for name in ('memory','noise'):
        shutil.copyfile(ROOT/f'tee/src/{name}.rs',dst/f'{name}.rs')
    snow=(HERE/'snow_traffic.rs').read_text().replace('fn seed(role:','pub(crate) fn seed(role:')
    snow=snow.replace('let prologue = u64::try_from(call.context).unwrap().to_be_bytes();',
                      'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());')
    (dst/'snow_traffic.rs').write_text(snow)
    check_hash(dst/'snow_traffic.rs',json.loads(PREVIOUS.read_bytes())['erased_vectors']['game_harness_sha256'])
    pre=(HERE/'resident_admission_vectors.rs').read_text().split('fn transfer(wire:',1)[0]
    pre=resident.once(pre,'type Machine = Scheduler<SnowGame,Cofactor,Sha>;', 'type Machine = Scheduler<Game,Cofactor,Sha>;')
    pre=resident.once(pre,'different_source:bool)->Machine','different_source:bool,change:Change)->Machine')
    pre=resident.once(pre,'Scheduler::new(SnowGame::new(true).0,2,2)', 'Scheduler::new(Game{real:SnowGame::new(true).0,change},2,2)')
    (dst/'main.rs').write_text(pre+VECTORS.read_text())
    (dst/'Cargo.toml').write_text(f'''[package]
name = "real-record-oracle"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "real-record-oracle"
path = "main.rs"
[dependencies]
curve25519-dalek = {{ version = "=4.1.3", default-features = false }}
sha2 = "=0.10.9"
zeroize = "=1.8.2"
snow = {{ path = {json.dumps(str(ROOT/'tee/vendor/snow'))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"] }}
''')
    lock=ROOT/'tee/Cargo.lock'
    shutil.copyfile(lock,dst/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],dst)
    selected=dependencies(dst/'Cargo.lock')
    if not selected or not selected <= dependencies(lock): raise ValueError('unqualified runtime dependency')
    capture(['cargo','rustc','--quiet','--release','--locked','--offline','--bin','real-record-oracle',
             '--target-dir',dst/'target','--',*lookup,*outer,*dummy,*driver],dst)
    _,out=capture([dst/'target/release/real-record-oracle'],dst)
    expected='None WrongRequestCipher WrongResponseCipher WrongReceipt WrongAuthorizedResponse ForeignResponseReceive DifferentHandshake WrongPrivateId WrongNamedBody CrossPort Reordered WrongAddress AbsentPort'.split()
    if out.splitlines()!=expected: raise ValueError('incomplete record correspondence fixture: '+out)
    return {'checked_schedules':expected, 'registry_packages':len(selected), 'independent_game_sha256':sha(dst/'snow_traffic.rs')}


def negatives(work,scheduler,flags):
    cases={
        'accept wrong attempt for a request send':('send_matches','call.session==a && matches!(call.channel,Input::InitiatorSend)','true && matches!(call.channel,Input::InitiatorSend)'),
        'ignore the response receive ciphertext':('receive_matches','record_bytes(d,hash) && record_bytes(v,wire)','record_bytes(d,hash)'),
        'approve a receipt for a different digest':('receive_matches','record_bytes(d,hash) && record_bytes(v,wire)','record_bytes(v,wire)'),
        'skip the source handshake comparison':('qualify_real_records','if !s.joins_endpoints(a,c,client,server){return None;}','if false{return None;}'),
        'bypass agreement with the primitive hash':('qualify_real_records','if !record_bytes(&hash,native_hash.bytes()){return None;}','if false{return None;}'),
    }
    original=scheduler.read_text()
    for name,(function,old,new) in cases.items():
        scheduler.write_text(resident.once(original,old,new))
        try:
            options=[arg for arg in flags if arg!='--no-cheating']
            code,output=capture([*options,'--verify-root','--verify-function',function,scheduler],work,ok=False)
        finally:
            scheduler.write_text(original)
        location=re.search(r'^error: (?:assertion failed|postcondition not satisfied|precondition not satisfied)\n\s*--> [^\n]*application_scheduler\.rs:(\d+):',output,re.M)
        start=original[:original.index('fn '+function+'(') if not function.startswith('qualify') else original.index('fn '+function+'<')].count('\n')+1
        if not(code and location and int(location[1])>=start and '0 verified, 1 errors (partial verification with `--verify-*`)' in output) or re.search(r'timed out|resource limit|error\[E',output,re.I):
            raise ValueError('wrong negative check for '+name+'\n'+output)
    return list(cases)


def check(work,verus):
    boundary,scheduler=stage(work)
    tool_hashes=json.loads(PREVIOUS.read_bytes())['tools_sha256']
    for name,digest in tool_hashes.items(): check_hash(verus.parent/name,digest)
    bf,sf=verifier(work,verus)
    bcount=strict([*bf,boundary],work)
    scount=strict([*sf,scheduler],work)
    controls=negatives(work,scheduler,sf)
    runs=erased(work,verus,boundary,scheduler)
    sources=[Path(__file__).resolve(),ARTICLE,HISTORY,VECTORS,HERE/'real_record_oracle_pair.rs',PREVIOUS,
             Path(resident.__file__),HERE/'resident_admission_vectors.rs',HERE/'snow_traffic.rs',
             ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',ROOT/'tee/Cargo.lock']
    return {'verified_production_boundary':bcount,'verified_joined_scheduler':scount,'rejected_controls':controls,
            'erased_vectors':runs,'tools_sha256':tool_hashes,'input_sha256':{str(p.relative_to(ROOT)):sha(p) for p in sources},
            'staged_scheduler_sha256':{p.name:sha(p) for p in sorted(scheduler.parent.glob('*.rs'))},
            'staged_boundary_sha256':{str(p.relative_to(boundary.parent)):sha(p) for p in sorted(boundary.parent.rglob('*.rs'))}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus: parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory() as directory:
        result=check(Path(directory),args.verus.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
