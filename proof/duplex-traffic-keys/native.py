"""Feed public seal outputs directly to the peer's original ARM64 open entry."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DECODER = HERE.parent / 'model-decoder'
PRIMITIVES = ROOT / 'experiments/static-sha256'


def load(path):
    return json.loads(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def corpus(role):
    low, high = (9, 61449) if role == 'request' else (10, 61450)
    lengths = sorted({low, low+1, high-1, high, 63, 64, 65, 255, 256, 257,
                      1024, 16383, 16384, 16400, 16401, *range(128, 192)})
    rows = []
    for n in lengths:
        label = b'fv-zdr public duplex example ' + role.encode() + struct.pack('<I', n)
        key = hashlib.sha256(label).digest()
        msg = hashlib.shake_256(label).digest(n)
        rows.append((key, msg))
    return rows


def invoke(runner, qemu, cpu, rows, sizes):
    data = bytearray(struct.pack('<Q', len(rows)))
    for key, payload in rows:
        data.extend(struct.pack('<Q',len(payload)) + key + payload)
    out = subprocess.run([qemu, '-cpu', cpu, runner], input=data, check=True,
                         capture_output=True, timeout=120).stdout
    if len(out) != sum(sizes):
        raise ValueError('incorrect provider return size')
    parts = []
    pos = 0
    for n in sizes:
        parts.append(out[pos:pos+n])
        pos += n
    return parts


def build(image, work, row, expected, client, sealed, clang, lld):
    sys.path.insert(0, str(PRIMITIVES))
    try:
        from check_primitive_vectors import build_linked_runner
    finally:
        sys.path.pop(0)
    asm = f'.set CLIENT,{int(client)}\n.set SEALED,{int(sealed)}\n' + (HERE / 'provider.S').read_text()
    # The parent linker joins the original PT_LOADs to this one extra runner.
    # The segment/flag/zero-fill comparison in that helper stays enabled.
    return build_linked_runner(image,work,clang,lld,{'provider':row},asm,expected)


def pair(sender, receiver, qemu, cpu, role):
    rows = corpus(role)
    wires = invoke(sender,qemu,cpu,rows,[len(p)+16 for _,p in rows])
    # The receiver always consumes the observed return; the reference table
    # below plays no part in constructing its input.
    received = invoke(receiver,qemu,cpu,[(key,c) for (key,_),c in zip(rows,wires)],
                      [len(p) for _,p in rows])
    archive = hashlib.sha256()
    for (k,p), c, got in zip(rows,wires,received):
        if got != p or c != ChaCha20Poly1305(k).encrypt(bytes(12),p,b''):
            raise ValueError(f'directional interoperability differs at {role} length {len(p)}')
        archive.update(struct.pack('<Q',len(p)) + c + got)
    return {'roundtrips':len(rows), 'payload_bytes':sum(len(p) for _,p in rows),
            'range':[len(rows[0][1]),len(rows[-1][1])], 'mod64':len({len(p)%64 for _,p in rows}),
            'wire_and_opened_sha256':archive.hexdigest()}


def replay(work, client, original, framed, clang, lld, qemu):
    request = load(DECODER/'client_request_seal_evidence.json')
    response = load(DECODER/'client_response_open_evidence.json')
    receive = load(DECODER/'transport-open-complete-evidence.json')
    send = load(DECODER/'transport-seal-evidence.json')
    client_hash = request['client_elf_sha256']
    if client_hash != response['client_elf_sha256']:
        raise ValueError('different client releases')
    writer = load(PRIMITIVES/'client-writer-layout.json')['client_writer_seal']
    reader = load(DECODER/'client-second-layout.json')['client_open']
    layout = load(PRIMITIVES/'primitive-layout.json')
    with tempfile.TemporaryDirectory(dir=work) as cw, tempfile.TemporaryDirectory(dir=work) as cr:
        cw = build(client,Path(cw),writer,client_hash,True,True,clang,lld)
        cr = build(client,Path(cr),reader,client_hash,True,False,clang,lld)
        result = {}
        for name, image in [('original',original),('framed',framed)]:
            expected = send['images'][name]['elf_sha256']
            if expected != receive['images'][name]['elf_sha256']:
                raise ValueError('different service releases')
            with tempfile.TemporaryDirectory(dir=work) as sw, tempfile.TemporaryDirectory(dir=work) as sr:
                sw = build(image,Path(sw),layout['aead_noise_encrypt'],expected,False,True,clang,lld)
                sr = build(image,Path(sr),layout['aead_noise_decrypt'],expected,False,False,clang,lld)
                profiles = {}
                for cpu in ('max','cortex-a53'):
                    profiles[cpu] = {'request':pair(cw,sr,qemu,cpu,'request'),
                                     'response':pair(sw,cr,qemu,cpu,'response')}
                result[name] = {'elf_sha256':expected,'profiles':profiles}
    return {'client_sha256':client_hash,'services':result}
