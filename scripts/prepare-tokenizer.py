#!/usr/bin/env python3
"""Compile the pinned Qwen tokenizer to immutable, allocation-free Rust tables.

Development-only: requires the pinned Python reference environment. Uses the
reference tokenizer's Unicode regex and normalization engines, not the host's
Unicode version, for runtime behavior. No network accesses.
"""
import hashlib
import json
from pathlib import Path
import struct
import unicodedata
import tokenizers
from tokenizers import Regex, normalizers, pre_tokenizers

assert tokenizers.__version__ == '0.21.4', 'Use the pinned reference-requirements.txt environment'
ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = Path((ROOT / '.tools/qwen3/snapshot.txt').read_text().strip())
DEST = ROOT / 'models/tokenizer'
DEST.mkdir(parents=True, exist_ok=True)
LOCK = json.loads((ROOT / 'models/qwen3-0.6b.json').read_text())
raw = (SNAPSHOT / 'tokenizer.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == LOCK['files']['tokenizer.json']
t = json.loads(raw)
assert t['normalizer'] == {'type': 'NFC'}
assert t['pre_tokenizer']['pretokenizers'][0]['pattern']['Regex'] == r"(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\r\n\p{L}\p{N}]?\p{L}+|\p{N}| ?[^\s\p{L}\p{N}]+[\r\n]*|\s*[\r\n]+|\s+(?!\S)|\s+"
assert t['model']['type'] == 'BPE' and not t['model']['ignore_merges']

def save(name, values):
    (DEST / name).write_bytes(struct.pack('<' + 'I' * len(values), *values))

bs = list(range(33,127)) + list(range(161,173)) + list(range(174,256))
cs = bs[:]
for b in range(256):
    if b not in bs:
        bs.append(b)
        cs.append(256 + len(cs) - 188)
byte_encoder = dict(zip(bs, map(chr, cs)))
byte_decoder = {v:k for k,v in byte_encoder.items()}
vocab = t['model']['vocab']
assert len(vocab) == 151643
entries = [None] * (max(x['id'] for x in t['added_tokens']) + 1)
for word, idx in vocab.items(): entries[idx] = bytes(byte_decoder[c] for c in word)
for a in t['added_tokens']:
    assert not a['single_word'] and not a['lstrip'] and not a['rstrip'] and not a['normalized']
    entries[a['id']] = a['content'].encode()
assert all(x is not None for x in entries)
offsets = [0]
blob = bytearray()
for entry in entries:
    blob += entry
    offsets.append(len(blob))
save('offsets.bin', offsets)
(DEST / 'bytes.bin').write_bytes(blob)
save('byte_tokens.bin', [vocab[byte_encoder[b]] for b in range(256)])
records = []
for rank, (left,right) in enumerate(t['model']['merges']):
    records.append((vocab[left], vocab[right], rank, vocab[left+right]))
records.sort()
assert len({(a,b) for a,b,_,_ in records}) == len(records)
save('merges.bin', [x for row in records for x in row])

# Extract categories from the same Oniguruma engine used by the reference.
all_chars = ''.join(chr(i) for i in range(0x110000) if not 0xd800 <= i <= 0xdfff)
def category(pattern):
    splitter = pre_tokenizers.Split(Regex(pattern), behavior='removed', invert=True)
    return [piece for piece,_ in splitter.pre_tokenize_str(all_chars)]
for name, pattern in [('letters', r'\p{L}+'), ('numbers', r'\p{N}+'), ('spaces', r'\s+')]:
    save(name+'.bin', [n for piece in category(pattern) for n in (ord(piece[0]),ord(piece[-1]))])

nfd, nfc = normalizers.NFD(), normalizers.NFC()
decompositions = []
compositions = []
max_decomposition = 1
for cp in range(0x110000):
    if 0xd800 <= cp <= 0xdfff or 0xac00 <= cp < 0xac00 + 11172: continue
    c = chr(cp)
    d = nfd.normalize_str(c)
    if d != c:
        values = list(map(ord,d))
        assert len(values) <= 4
        assert len(d.encode('utf-8')) <= 4 * len(c.encode('utf-8'))
        max_decomposition = max(max_decomposition,len(values))
        decompositions.append([cp,len(values),*values,*([0]*(4-len(values)))])
        prefix = nfc.normalize_str(d[:-1])
        if len(prefix) == 1 and nfc.normalize_str(d) == c:
            compositions.append([ord(prefix),ord(d[-1]),cp])
save('decompositions.bin', [n for row in decompositions for n in row])
compositions.sort()
save('compositions.bin', [n for row in compositions for n in row])

# Numeric combining classes only express relative order. Infer each class from
# the reference's canonical reorder operation. Host Unicode supplies anchors,
# but no classifications of the characters being emitted.
anchors = {}
for c in all_chars:
    cc = unicodedata.combining(c)
    if cc and nfd.normalize_str(c) == c:
        # The reference normalizer can use older Unicode data than Python/regex.
        # A newly assigned anchor would act as a class-zero boundary there.
        if nfd.normalize_str('a\u0345'+c) != 'a\u0345'+c or nfd.normalize_str('a'+c+'\u0334') != 'a'+c+'\u0334':
            anchors.setdefault(cc,c)
classes = sorted(anchors)
lo, hi = anchors[classes[0]], anchors[classes[-1]]
combining = []
for piece in category(r'\p{M}+'):
    for c in piece:
        if nfd.normalize_str(c) != c: continue
        if nfd.normalize_str('a'+hi+c) == 'a'+hi+c and nfd.normalize_str('a'+c+lo) == 'a'+c+lo:
            continue
        found = None
        for cc in classes:
            anchor = anchors[cc]
            if nfd.normalize_str('a'+anchor+c) == 'a'+anchor+c and nfd.normalize_str('a'+c+anchor) == 'a'+c+anchor:
                found = cc
                break
        assert found is not None, f'new combining class without an anchor: U+{ord(c):04X}'
        combining.append([ord(c),found])
combining.sort()
save('combining.bin', [n for row in combining for n in row])
metadata = {'model':LOCK['model'], 'revision':LOCK['revision'],
    'source_sha256':LOCK['files']['tokenizer.json'], 'tokenizers_version':tokenizers.__version__,
    'vocabulary':len(entries), 'base_vocabulary':len(vocab), 'merges':len(records),
    'max_canonical_decomposition':max_decomposition,
    'special_tokens':[x['id'] for x in t['added_tokens'] if x['special']],
    'files':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(DEST.glob('*.bin'))}}
(DEST / 'manifest.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps({'files':len(metadata['files']), 'table_bytes':sum(p.stat().st_size for p in DEST.glob('*.bin')), 'tokenizers_version':tokenizers.__version__}))
