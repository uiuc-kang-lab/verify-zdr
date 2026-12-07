"""Compare the ordinary service body after independently checked ghost erasure."""
import hashlib
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOKENS = runpy.run_path(str(ROOT/'proof/offer-verifier-queries/erasure.py'))


def visible(source):
    end = TOKENS['block_end']
    while match := re.search(r'\bproof\s*\{',source):
        source = source[:match.start()] + source[end(source,match.end()-1):]
    while match := re.search(r'\blet\s+ghost\s+',source):
        depth = 0
        for i in range(match.end(),len(source)):
            ch = source[i]
            depth += int(ch in '([{') - int(ch in ')]}')
            if ch==';' and not depth:
                source = source[:match.start()] + source[i+1:]
                break
        else:
            raise ValueError('unterminated ghost declaration')
    # hide changes only solver unfolding inside the Verus body.
    source = re.sub(r"\bhide\((?:cut::recorded|cut::attempted|cut::sealed|crate::duplex_response::observed)\);","",source)
    return TOKENS['tokens'](source)


def check(lib):
    target = lib.with_name('effects.rs')
    original = ROOT/'tee/boundary/src/effects.rs'
    before = visible(TOKENS['body'](original.read_text(),'serve'))
    after = visible(TOKENS['body'](target.read_text(),'serve'))
    # This receipt-read error arm acquired a proof block, requiring the Rust
    # braces around the same return expression. Remove only these two braces.
    wrapped = 'Err(e)=>{return Report{result:Err(e),events:Ghost(events)}}};let digest=P::sha256'
    bare = 'Err(e)=>return Report{result:Err(e),events:Ghost(events)}};let digest=P::sha256'
    needle = TOKENS['tokens'](wrapped)
    if sum(after[i:i+len(needle)]==needle for i in range(len(after)))!=1:
        raise ValueError('different receipt read arm')
    TOKENS['replace_tokens'](after,wrapped,bare)
    if before!=after:
        raise ValueError('different executable server body')
    actual = 'offer::encode(bytes,offer::Offer {key:self.key,deployment:self.deployment,'
    for path in (original.with_name('server.rs'),lib.with_name('server.rs')):
        if path.read_text().count(actual)!=1:
            raise ValueError('different offer encoder source resolution')
    return hashlib.sha256('\n'.join(before).encode()).hexdigest()
