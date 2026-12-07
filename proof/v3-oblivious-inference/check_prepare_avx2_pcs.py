"""Bind the public native tokenizer argument/PC traces for the AVX2 libc class."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_prepare_scalar_pcs import render_table

TABLE=Path(__file__).with_name("prepare_avx2_pcs.rs")
DIGEST="6defd8ac8fd176ed00712058729f856da910be1cc5df892e47beb630a38a6bb8"


def render(traces):
    source=json.dumps(traces,separators=(",",":")).encode()
    if sha256(source).hexdigest()!=DIGEST:
        raise ValueError("different enrolled AVX2 tokenizer layout or PC trace")
    by_length={}
    for _,pcs in traces:
        if by_length.setdefault(str(len(pcs)),pcs)!=pcs:
            raise ValueError("ambiguous AVX2 leaf PC order at the same price")
    return render_table(by_length,0xdc3ad0,"//! Generated from the enrolled AVX2 tokenizer libc PC trace.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("schedules",type=Path)
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    output=render(json.loads(args.schedules.read_bytes()))
    if args.write:
        TABLE.write_text(output)
    elif output!=TABLE.read_text():
        raise ValueError("stored AVX2 tokenizer PC table differs from trace")
