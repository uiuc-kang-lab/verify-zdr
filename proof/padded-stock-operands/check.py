"""Verify the stock padded dummy, replay the CLI decoder and verify the packet operand."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
GEN=HERE.parent/'padded-packet-submission'
MANIFEST=HERE.parent/'shared-responder-v2/late-private-qualified-exports.json'
PROTO=ROOT/'tee/nitro/src/protocol.rs'
CONFIG=ROOT/'tee/nitro/src/config.rs'
CODEC=HERE.parent/'padded-record/codec.rs'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(exports,work):
    prior=json.loads((GEN/'evidence.json').read_bytes())
    for f,h in prior['source_sha256'].items():
        if sha(ROOT/f)!=h: raise ValueError(f)
    for f,h in prior['confined_boundary_exports'].items():
        if sha(exports/f)!=h: raise ValueError(f)
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    for f,h in prior['tools_sha256'].items():
        if sha(verifier.parent/f)!=h: raise ValueError(f)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=prior['rustc_sha256']: raise ValueError('different rustc')
    paths=[Path(__file__).resolve(),HERE/'stock.rs',GEN/'evidence.json',PROTO,CONFIG]
    pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    config=CONFIG.read_text()
    for line in ['pub const MAX_INPUT: usize = 16 * 1024;','pub const MAX_NEW_TOKENS: usize = 256;']:
        if config.count(line)!=1: raise ValueError(line)
    protocol=PROTO.read_text()
    if 'session,&[0;8],body,' not in protocol: raise ValueError('changed stock request ID')
    parser=protocol[protocol.index('pub fn decode_request('):protocol.index('#[cfg(test)]',protocol.index('pub fn decode_request('))]
    src=work/'src'
    src.mkdir()
    codec=work/'padded-record'
    codec.mkdir()
    shutil.copyfile(CODEC,codec/'codec.rs')
    lib=src/'lib.rs'
    lib.write_text((GEN/'submission.rs').read_text()+'\npub mod stock;\n')
    stock=src/'stock.rs'
    original=(HERE/'stock.rs').read_text()
    stock.write_text(original)
    flags=['--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--crate-type','rlib','--crate-name','stock_operands','--out-dir',str(work)]
    def verify(opts):
        return subprocess.run([verifier,'--import',f'confined_boundary={exports}/confined_boundary.vir','--num-threads','1','--triggers-mode','silent',*flags,*opts,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
    good=verify(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise RuntimeError(good.stdout[-4200:])
    native=work/'native.rs'
    native.write_text("""extern crate confined_boundary;
extern crate stock_operands;
use stock_operands::{Direction,stock};
#[derive(Debug)]pub enum ServiceError{Rejected}
const MAX_INPUT:usize=16384;const MAX_NEW_TOKENS:usize=256;
"""+parser+"""
fn main(){
 for cap in [8u32,61440]{
  let mut req=vec![1u8;17];req[1..9].fill(0);req[9..].copy_from_slice(b"ZNR1\\x00\\x00\\x00\\x01");
  let (_,wire)=stock::submit(Direction::Initiator,cap,&req);
  let n=u32::from_be_bytes(wire[..4].try_into().unwrap()) as usize;
  let r=&wire[4..4+n];
  assert!(confined_boundary::records::validate_request(r,cap as usize));
  assert_eq!(&r[1..9],&[0;8]);
  assert_eq!(decode_request(&r[9..]).unwrap(),("",1));
 }
 for cap in [1u32,61440]{
  let (_,wire)=stock::submit(Direction::Responder,cap,&[2,0,0,0,0,0,0,0,0,3]);
  let n=u32::from_be_bytes(wire[..4].try_into().unwrap()) as usize;
  let r=&wire[4..4+n];
  assert_eq!(confined_boundary::records::validate_response(r,&[0;8],cap as usize),Some(0));
  assert!(r[10..].is_empty());
 }
}
""")
    binary=work/'native'
    subprocess.run([rustc,'--edition=2021','--extern',f'stock_operands={work}/libstock_operands.rlib',
        '--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','-L',f'dependency={verifier.parent}',
        '-L',f'dependency={exports}',str(native),'-o',str(binary)],check=True)
    subprocess.run([binary],check=True)
    changes=[('wrong_token_budget','validate','==Some(1u32)','==Some(2u32)'),
             ('different_client_id','validate','let id=[0u8;8];','let id=[1u8;8];')]
    for name,fn,a,b in changes:
        if original.count(a)!=1: raise ValueError(name)
        stock.write_text(original.replace(a,b))
        bad=verify(['--verify-only-module','stock','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout):
            raise RuntimeError(name+'\n'+bad.stdout[-3000:])
    if any(sha(ROOT/k)!=v for k,v in pins.items()): raise ValueError('changed during proof')
    return dict(verified=int(count[1]),rejected_changes=[c[0] for c in changes],
        native={'request_caps':[8,61440],'response_caps':[1,61440],'decoded_request':['',1],'decoded_response_status':0},
        inputs_sha256=pins)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(replay(cli.parse_args().exports.resolve(),Path(scratch)),indent=2,sort_keys=True))
