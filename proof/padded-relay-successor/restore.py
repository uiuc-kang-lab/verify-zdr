"""Restore the retained ARM64 relay as an executable at a new path."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE_SHA = '63c27a3f0695e728c9cd68595e8a1fa1fb39fcf737c5c8aad67c9a1c88561362'
ELF_SHA = '119e961aa340f839d66303a82c2fadfd3045f4a99b06589296f601c040dcd164'
ELF_SIZE = 690984


def restore(path):
    compressed = (HERE / 'nitro-relay.xz').read_bytes()
    if hashlib.sha256(compressed).hexdigest() != ARCHIVE_SHA:
        raise ValueError('relay archive differs from the retained archive')
    data = lzma.decompress(compressed, format=lzma.FORMAT_XZ)
    if len(data) != ELF_SIZE or hashlib.sha256(data).hexdigest() != ELF_SHA:
        raise ValueError('unexpected relay ELF identity')
    with tempfile.NamedTemporaryFile(dir=path.parent) as staged:
        staged.write(data)
        staged.flush()
        os.fchmod(staged.fileno(), 0o755)
        os.link(staged.name, path)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('new_relay', type=Path)
    args = parser.parse_args()
    restore(args.new_relay)
    print(f'{ELF_SHA}  {args.new_relay}')
