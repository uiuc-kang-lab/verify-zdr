"""Compare complete request bytes in two ordinary, independently staged native builds.

Run with Python and the offline Cargo dependencies used for stage_shared_client.
With system OpenSSL installed, set OPENSSL_NO_VENDOR=1 to use it.
Tests use public fixture inputs. The preparation harness bypasses the handshake
to call each role's actual input routine. No target ELF or Nitro epoch is attested.
"""
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile

from mailbox_shadow import public_hello_request
from stage_shared_client import build_sources


def write_preparation_probe(tee):
    client = tee/'nitro/src/bin/client.rs'
    code = client.read_text()
    if code.count('fn main() {') != 1:
        raise ValueError('unexpected staged client entry point')
    # Expose only the returned request or rejection from the unchanged private routines.
    client.with_name('audit-preparation.rs').write_text(code.replace('fn main() {','fn original_main() {') + '''
fn main() {
    let mut body=[0u8; confined_inference::v3_wire::REQUEST_BYTES];
    let result=match std::env::args().nth(1).as_deref() {
        Some("genuine")=>prepare_genuine(&mut body), Some("cover")=>prepare_cover(&mut body),
        _=>panic!(),
    };
    if result.is_err() { std::process::exit(2); }
    std::io::stdout().write_all(&body).unwrap();
}
''')


def build(work, name, *, verified):
    root = work/name
    root.mkdir()
    source = root/'source'
    build_sources(source, root/'genuine', contiguous=True, contiguous_receipt=True,
                  verified_canonical_batch=verified)
    tee = source/'tee'
    write_preparation_probe(tee)
    target = work/'target'
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    subprocess.run(['cargo','build','--offline','--locked','--release','-p','confined-nitro',
                    '--bin','mailbox-encode','--bin','audit-preparation'], cwd=tee, env=env, check=True)
    for exe in ('mailbox-encode','audit-preparation'):
        shutil.copy2(target/'release'/exe, root/exe)
    return root


def corpus():
    # Page and capacity witnesses from check_decomposition_native plus the
    # repeated descending and equal classes used by check_fixed_order_native.
    valid = {p.encode() for p in ('','ß','Ω','각','가','e\u0301','\u1f82','Привет!','界'*21,
             '\0','a\0b','😀'*16,'\u0390'*32,'\U0001d160'*16,'hello','é',
             '가','각','What is 2 + 2?'.ljust(64))}
    valid.update(b'a'*i for i in range(65))
    marks = ['\u0315','\u0300','\u0301','\u0327']
    valid.update(((a+b)*15).encode() for a in marks+['a','\0'] for b in marks+['b'])
    invalid = {b'a'*65,b'\xff',b'\xe2\x82',b'\xc0\x80',b'a'*63+b'\xc2',b'\xed\xa0\x80',
               b'\xf4\x90\x80\x80',b'\x80',b'a'*64+b'\0'}
    return valid, invalid


def check(roots):
    valid, invalid = corpus()
    records = {}
    for prompt in sorted(valid | invalid):
        old, new = (subprocess.check_output([root/'mailbox-encode'], input=prompt) for root in roots)
        if old != new or len(new) != 1052:
            raise ValueError('different bounded request')
        if prompt in invalid:
            if any(new):
                raise ValueError('expected malformed envelope')
        else:
            tag, used, *ids = struct.unpack('>4sI261I',new)
            if tag != b'V3Q1' or not 0 < used <= 261 or any(i >= 151936 for i in ids[:used]) or any(ids[used:]):
                raise ValueError('invalid accepted record')
        records[prompt] = new
    if records[b'hello'] != public_hello_request() or any(records[a.encode()] != records[b.encode()]
            for a,b in [('é','e\u0301'),('가','가'),('각','각')]):
        raise ValueError('known record or normalization equivalence failed')
    for root in roots:
        for prompt in [b'',b'hello',b'a'*64,'각'.encode(),'각'.encode(),'\u0390'.encode()*32,
                       'e\u0301'.encode(),'ß'.encode(),'Ω'.encode(),'Привет!'.encode(),b'\xff',b'\xe2\x82',b'a'*65]:
            result = subprocess.run([root/'audit-preparation','genuine'],input=prompt,capture_output=True)
            expected = (2,b'') if prompt in invalid else (0,records[prompt])
            if (result.returncode,result.stdout) != expected:
                raise ValueError('unexpected genuine preparation result')
        for admission in (b'\1', b'\0', b'\2', b''):
            parent, child = socket.socketpair()
            with parent, child, subprocess.Popen([root/'audit-preparation','cover'],stdin=child,
                                                 stdout=subprocess.PIPE) as proc:
                try:
                    child.close()
                    parent.settimeout(45)
                    if parent.recv(1) != b'P':
                        raise ValueError('missing preparation request')
                    parent.sendall(admission)
                    parent.shutdown(socket.SHUT_WR)
                    output, _ = proc.communicate(timeout=45)
                    expected = (0,public_hello_request()) if admission == b'\1' else (2,b'')
                    if (proc.returncode,output) != expected:
                        raise ValueError('unexpected cover preparation result')
                finally:
                    if proc.poll() is None:
                        proc.kill()
    print(f'{len(valid)} accepted and {len(invalid)} rejected complete requests matched; '
          '13 genuine inputs and four cover owner responses checked in each build.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        check([build(work,'historical',verified=False),build(work,'verified',verified=True)])
