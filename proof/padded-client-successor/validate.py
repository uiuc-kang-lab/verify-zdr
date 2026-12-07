"""Exercise the selected native client with the original padded refusal fixture."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import platform
import socket
import subprocess
import tempfile

from restore import check_client, ELF_SHA, HERE


def replace_once(text, anchor, replacement):
    if text.count(anchor) != 1:
        raise ValueError(f'fixture anchor changed: {anchor}')
    return text.replace(anchor, replacement)


def validate(client):
    root = HERE.parents[1]
    original = HERE.parent / 'padded-arm64/smoke.py'
    code = original.read_bytes()
    digest = hashlib.sha256(code).hexdigest()
    if digest != '67b9aa4a2ea03b1d719090bbe2db330b5c3928be4495335ab7d92e77b251640c':
        raise ValueError('fixture digest mismatch')
    if (platform.system(), platform.machine()) != ('Linux', 'aarch64'):
        raise ValueError('requires native AArch64 Linux')
    manifest = root / 'tee/nitro/local-validation.json'
    if hashlib.sha256(manifest.read_bytes()).hexdigest() != MANIFEST_SHA:
        raise ValueError('fixture policy input mismatch')
    check_client(client.read_bytes())
    text = code.decode()
    function, = [n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == 'run']
    body = ast.get_source_segment(text, function)
    body = replace_once(body, "    qemu = shutil.which('qemu-aarch64')\n    if qemu is None:\n        raise ValueError('qemu-aarch64 required')\n", '')
    body = replace_once(body, "[qemu,client,policy,addr,'1']", "[client,policy,addr,'1']")
    body = replace_once(body, "'emulator':subprocess.check_output([qemu,'--version'],text=True).splitlines()[0]",
                        "'execution':'native aarch64 Linux'")
    body = replace_once(body, 'replay.fixture.sha(client)', 'ELF_SHA')
    env = dict(ROOT=root, ELF_SHA=ELF_SHA, json=json, Path=Path, socket=socket,
               subprocess=subprocess, tempfile=tempfile)
    exec(compile(body, str(original), 'exec'), env)
    result = env['run'](client)
    check_client(client.read_bytes())
    return {**result, 'original_fixture_sha256': digest, 'policy_input_sha256': MANIFEST_SHA}


MANIFEST_SHA = '713cfcfb39b3e4b5d7c0a00e91793b5d0ae4c925bc18784b192dce3f5fc1018c'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client', type=Path)
    print(json.dumps(validate(parser.parse_args().client.resolve()), indent=2, sort_keys=True))
