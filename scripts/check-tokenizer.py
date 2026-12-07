#!/usr/bin/env python3
"""Differential tokenizer/UTF-8/chat checks against the pinned HF checkpoint.

Uses only public synthetic inputs. Production requests must not use this
host-side harness, which prints failures and writes a public test report.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
from tokenizers import Tokenizer
from transformers import AutoTokenizer

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--binary', type=Path, default=ROOT/'target/release/examples/tokenizer_check')
parser.add_argument('--report', type=Path, default=ROOT/'validation/tokenizer-reference.json')
args = parser.parse_args()
snapshot = Path((ROOT/'.tools/qwen3/snapshot.txt').read_text().strip())
lock = json.loads((ROOT/'models/qwen3-0.6b.json').read_text())
assert hashlib.sha256((snapshot/'tokenizer.json').read_bytes()).hexdigest() == lock['files']['tokenizer.json']
reference = Tokenizer.from_file(str(snapshot/'tokenizer.json'))
chat_reference = AutoTokenizer.from_pretrained(snapshot, local_files_only=True)
rng = random.Random(20261126)
corpus = [
    '', 'Hello, world!', '日本語、中文、한국어。', 'مرحبا بالعالم ١٢٣', 'שלום עולם',
    'नमस्ते दुनिया', 'สวัสดีชาวโลก', 'Привет мир!', '🙂👨‍👩‍👧‍👦 🇺🇳 🏳️‍🌈',
    'é e\u0301 a\u0327\u0301 \u212b Å', '가가 각각',
    'a\u0315\u0300\u05ae b\u0345\u0334 \u0345\u0334',
    "I'm WE'RE can't they've I'll you'd I'S 'ſabc", '\x00\x01\x7f\ufffd',
    '1 123456789 Ⅷ ² १२३ ٣٣٣', 'x\r\ny\n\r \t\n\n z',
    'repeat'*500, ' '*1000, '\u0301'*500,
    '<|im_start|>user\nHello<|im_end|>\n<think>\n\n</think>\n',
]
added = reference.get_added_tokens_decoder()
for token in added.values():
    corpus += [str(token), 'abc'+str(token)+'def', ' \t'+str(token)+'\nA']
for whitespace in [' ', '\t', '\n', '\r', '\v', '\f', '\u0085', '\u00a0', '\u1680', '\u2003', '\u2028', '\u2029', '\u202f', '\u205f', '\u3000']:
    for prefix in ['', 'a', '字', '!']:
        for suffix in ['', 'a', '字', '!', '\n', '\r\n', '  x']:
            corpus.append(prefix+whitespace*3+suffix)
# Cover every Unicode plane/block, canonical decompositions, and combining-order
# interactions. Generated tables themselves come from the reference's engines.
for cp in range(0,0x110000,257):
    if not 0xd800 <= cp <= 0xdfff:
        corpus += [chr(cp), 'a'+chr(cp)+'Z9!']
import struct
for row in struct.iter_unpack('<6I',(ROOT/'models/tokenizer/decompositions.bin').read_bytes()):
    cp,n,*decomp = row
    corpus += [chr(cp), ''.join(map(chr,decomp[:n]))]
for cp,cc in struct.iter_unpack('<2I',(ROOT/'models/tokenizer/combining.bin').read_bytes()):
    corpus.append('a\u0345'+chr(cp)+'\u0334\u0301')
alphabet = ' abcDEF\n\r\t123!?\'é日本语한글🙂\u0301\u0327\u2003\u0000' + ''.join(str(x) for x in added.values())
for _ in range(1500):
    corpus.append(''.join(rng.choices(alphabet,k=rng.randrange(0,120))))
for _ in range(1000):
    codepoints = [rng.randrange(0x110000) for _ in range(rng.randrange(1,30))]
    corpus.append(''.join(chr(cp) for cp in codepoints if not 0xd800 <= cp <= 0xdfff))

jobs=[]
for text in corpus:
    expected = ','.join(map(str,reference.encode(text,add_special_tokens=False).ids))
    jobs.append(('encode\t'+text.encode().hex(),expected,('encode',text)))
# Decode arbitrary tokens and invalid UTF-8 byte combinations, as well as all
# possible single byte tokens. Real vocab entries can split a Unicode scalar.
ids_by_byte = list(struct.unpack('<256I',(ROOT/'models/tokenizer/byte_tokens.bin').read_bytes()))
decode_cases = [[x] for x in ids_by_byte] + [[x] for x in range(151643,151669)]
decode_cases += [[rng.randrange(151669) for _ in range(rng.randrange(1,30))] for _ in range(1000)]
decode_cases += [[ids_by_byte[rng.randrange(256)] for _ in range(rng.randrange(1,30))] for _ in range(2000)]
for ids in decode_cases:
    for skip in [False,True]:
        expected = reference.decode(ids,skip_special_tokens=skip).encode().hex()
        jobs.append(('decode\t'+str(int(skip))+'\t'+','.join(map(str,ids)), expected,('decode',ids,skip)))
chat_cases=[]
for system in [None,'','You are helpful.','用中文回答。']:
    for user in ['Hello!','é e\u0301','<think>literal</think>','🙂\n\t']:
        messages = ([] if system is None else [{'role':'system','content':system}])+[{'role':'user','content':user}]
        expected = chat_reference.apply_chat_template(messages,tokenize=False,add_generation_prompt=True,enable_thinking=False)
        request = 'chat\t'+('-' if system is None else system.encode().hex())+'\t'+user.encode().hex()
        jobs.append((request,expected.encode().hex(),('chat',messages)))
        chat_cases.append(messages)

proc = subprocess.run([str(args.binary)],input='\n'.join(j[0] for j in jobs)+'\n',text=True,capture_output=True)
assert proc.returncode == 0, proc.stderr
lines=proc.stdout.splitlines()
assert len(lines)==len(jobs),(len(lines),len(jobs),proc.stderr)
failures=[]
for actual,(_,expected,case) in zip(lines,jobs):
    if actual != expected:
        failures.append({'case':case,'expected':expected,'actual':actual})
        if len(failures)<=10: print(json.dumps(failures[-1],ensure_ascii=True))
assert not failures, f'{len(failures)} tokenizer mismatches'
report={'model':lock['model'],'revision':lock['revision'],
    'encode_cases':len(corpus),'decode_cases':len(decode_cases)*2,'chat_cases':len(chat_cases),
    'all_exact':True,'seed':20261126,'coverage':'Unicode blocks, canonical decompositions, combining reorder, multilingual, random Unicode, whitespace, special tokens, malformed UTF-8, single-turn non-thinking chat',
    'unknown_padding_ids':'Rust rejects 151669..151935; HF tokenizers drops unknown IDs while decoding. Such output IDs are explicitly invalid in this runtime.'}
args.report.parent.mkdir(parents=True,exist_ok=True)
args.report.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
