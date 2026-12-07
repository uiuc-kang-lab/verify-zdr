"""Restore the selected unsigned client to a new file."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / 'nitro-client.xz'
ARCHIVE_SHA = '500abe88bd00dcf51a1b0d8bc89b6becb0e09065bce4429935711fda53d585a5'
ELF_SHA = '93b738ff78d732609904265deba883e236b424f37d91d3405539d3a8df202780'
ELF_SIZE = 5482968


def check_client(data):
    if len(data) != ELF_SIZE or hashlib.sha256(data).hexdigest() != ELF_SHA:
        raise ValueError('unexpected client identity')


def restore(output):
    archive = ARCHIVE.read_bytes()
    if hashlib.sha256(archive).hexdigest() != ARCHIVE_SHA:
        raise ValueError('client archive digest mismatch')
    data = lzma.decompress(archive, format=lzma.FORMAT_XZ)
    check_client(data)
    with tempfile.NamedTemporaryFile(dir=output.parent) as tmp:
        tmp.write(data)
        tmp.flush()
        os.fchmod(tmp.fileno(), 0o755)
        os.link(tmp.name, output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('new_client', type=Path)
    output = parser.parse_args().new_client
    restore(output)
    print(f'{ELF_SHA}  {output}')
