#!/usr/bin/env python3
"""Verify the actual fixed-profile NK core and reject semantic mutations.

No executable helper is replaced by a stub. Syntax errors, unsupported verifier
constructs, resource limits and timeouts do not count as proof rejection.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'tee/boundary/src'
OUT = ROOT / 'target/noise-refinement'
MUTATIONS = [
 ('clamp-keeps-low-bit','out[0]&=248;','out[0]&=249;','noise_encoding'),
 ('clamp-keeps-top-bit','out[31]=(out[31]&127)|64;','out[31]=out[31]|64;','noise_encoding'),
 ('clamp-omits-high-bit','out[31]=(out[31]&127)|64;','out[31]=out[31]&127;','noise_encoding'),
 ('model-hkdf-wrong-counter','0x36)+(first+seq![2u8])));','0x36)+(first+seq![3u8])));','noise_encoding'),
 ('model-packet-reversed','packet:public+tag','packet:tag+public','noise_encoding'),
 ('model-encrypt-wrong-nonce','P::seal_model(pair.1,0,mixed,Seq::empty())','P::seal_model(pair.1,1,mixed,Seq::empty())','noise_encoding'),
 ('model-decrypt-wrong-nonce','P::open_model(pair.1,0,mixed,packet.skip(32))','P::open_model(pair.1,1,mixed,packet.skip(32))','noise_encoding'),
 ('model-split-wrong-input','derive::<P>(ck,Seq::empty())','derive::<P>(ck,seq![1u8])','noise_encoding'),
 ('reject-all-writes','if !nonzero(shared.bytes()) {return false;}','if true {return false;}'),
 ('reject-all-reads','if packet.len()!=48 {return None;}','if true {return None;}'),
 ('reject-all-nonzero-dh','combined!=0\n}', 'false\n}'),
 ('wrong-inner-pad','inner[i]=bytes[i]^0x36u8;','inner[i]=bytes[i]^0x35u8;'),
 ('wrong-outer-pad','outer[i]=bytes[i]^0x5cu8;','outer[i]=bytes[i]^0x5du8;'),
 ('wrong-extract-input','let extracted=hmac(p,ck,input);','let extracted=hmac(p,ck,&[]);'),
 ('wrong-expand-counter','second_input[32]=2;','second_input[32]=3;'),
 ('wrong-protocol-name','{ [78,111,105,115,101,95,78,75,','{ [79,111,105,115,101,95,78,75,'),
 ('omit-prologue','let h=p.hash(&name,prologue);','let h=p.hash(&name,&[]);'),
 ('omit-static-key','let h=p.hash(h.bytes(),remote);','let h=p.hash(h.bytes(),&[]);'),
 ('wrong-initial-ck','Symmetric {ck,h}\n}', 'Symmetric {ck:h,h:ck}\n}'),
 ('accept-zero-dh-write','if !nonzero(shared.bytes()) {return false;}','if false && !nonzero(shared.bytes()) {return false;}'),
 ('accept-zero-dh-read','if !nonzero(shared.bytes()) {return None;}','if false && !nonzero(shared.bytes()) {return None;}'),
 ('wrong-handshake-nonce','p.seal(&key,0,h.bytes(),&empty,&mut tag);','p.seal(&key,1,h.bytes(),&empty,&mut tag);'),
 ('wrong-handshake-ad','p.seal(&key,0,h.bytes(),&empty,&mut tag);','p.seal(&key,0,&[],&empty,&mut tag);'),
 ('omit-ephemeral-wire','output[..32].copy_from_slice(&public);','output[..32].copy_from_slice(peer);'),
 ('omit-tag-wire','output[32..].copy_from_slice(&tag);',''),
 ('wrong-handshake-open-nonce','p.open(&key,0,h.bytes(),&packet[32..],&mut empty)','p.open(&key,1,h.bytes(),&packet[32..],&mut empty)'),
 ('skip-handshake-authentication','match p.open(&key,0,h.bytes(),&packet[32..],&mut empty) {Some(0)=>{},_=>return None};',''),
 ('wrong-initiator-split','split(&mut i.p,i.state,true)','split(&mut i.p,i.state,false)'),
 ('wrong-responder-split','split(&mut r.p,r.state,false)','split(&mut r.p,r.state,true)'),
 ('transport-send-reuse','let used=self.sent; self.sent=true;','let used=false; self.sent=true;'),
 ('transport-receive-reuse','let used=self.received; self.received=true;','let used=false; self.received=true;'),
 ('transport-send-not-consumed','let used=self.sent; self.sent=true;','let used=self.sent; self.sent=false;'),
 ('transport-receive-not-consumed','let used=self.received; self.received=true;','let used=self.received; self.received=false;'),
 ('transport-wrong-send-key','self.p.seal(&self.keys.send,0,','self.p.seal(&self.keys.receive,0,'),
 ('transport-wrong-receive-key','self.p.open(&self.keys.receive,0,','self.p.open(&self.keys.send,0,'),
 ('transport-wrong-send-nonce','self.p.seal(&self.keys.send,0,','self.p.seal(&self.keys.send,1,'),
 ('transport-wrong-receive-nonce','self.p.open(&self.keys.receive,0,','self.p.open(&self.keys.receive,1,'),
 ('transport-failure-not-poisoned','None=> {self.failed=true;self.p.wipe(plaintext);Err(Failure::Crypto)}','None=> {self.failed=false;self.p.wipe(plaintext);Err(Failure::Crypto)}'),
 ('transport-failure-not-wiped','None=> {self.failed=true;self.p.wipe(plaintext);Err(Failure::Crypto)}','None=> {self.failed=true;Err(Failure::Crypto)}'),
]

def verify(directory):
 return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--no-cheating','--triggers-mode','silent',str(directory/'lib.rs')],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)


def semantic_failure(result,module):
 out=result.stdout
 return (result.returncode != 0
    and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',out)
    and re.search(r'error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied|decreases not satisfied)',out)
    and module+'.rs:' in out
    and not re.search(r'rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E|not supported',out,re.I))

OUT.mkdir(parents=True,exist_ok=True)
modules={name:(SOURCE/(name+'.rs')).read_text() for name in ('noise_nk','noise_encoding')}
for code in modules.values():
 if re.search(r'\b(?:assume|admit)\s*\(|external_body|assume_specification',code):
  raise SystemExit('Target core contains a local proof escape')
with tempfile.TemporaryDirectory(prefix='zdr-noise-refinement-') as temp:
 directory=Path(temp)
 required=('records','composition','preimage','offer','handshake','freshness','noise_nk','noise_encoding')
 # Disable unrelated declarations in place. An existing cfg or doc attribute
 # must stay attached to its own item, including after the final module.
 lib=(SOURCE/'lib.rs').read_text()
 declaration=re.compile(r'^pub mod ([A-Za-z_][A-Za-z0-9_]*);$', re.M)
 declared=declaration.findall(lib)
 if any(declared.count(name)!=1 for name in required):
  raise SystemExit('Required Noise refinement module declaration changed')
 lib=declaration.sub(lambda m: m[0] if m[1] in required else '#[cfg(any())]\n'+m[0], lib)
 (directory/'lib.rs').write_text(lib)
 for name in required:
  (directory/(name+'.rs')).write_bytes((SOURCE/(name+'.rs')).read_bytes())
 baseline=verify(directory)
 (OUT/'baseline.log').write_text(baseline.stdout)
 if baseline.returncode: raise SystemExit('NK baseline failed: '+str(OUT/'baseline.log'))
 results={}
 for case in MUTATIONS:
  name,old,new,*selection=case
  module=selection[0] if selection else 'noise_nk'
  code=modules[module]
  if code.count(old)!=1: raise SystemExit('Mutation anchor drift: '+name)
  (directory/(module+'.rs')).write_text(code.replace(old,new))
  result=verify(directory)
  (OUT/(name+'.log')).write_text(result.stdout)
  (directory/(module+'.rs')).write_text(code)
  if not semantic_failure(result,module): raise SystemExit('Mutation was not rejected semantically: '+name)
  results[name]='rejected'
  print('NK proof rejected: '+name,flush=True)
 (OUT/'mutations.json').write_text(json.dumps(results,indent=2)+'\n')
print('NK source proof passed; '+str(len(MUTATIONS))+' semantic mutants rejected.')
