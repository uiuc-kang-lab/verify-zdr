"""Identify the exact client-policy encoding covered by the raw approval proof."""
import json
import re


def matches(raw, manifest, pcrs):
    """Inputs are the independently checked release manifest and PCR0–2."""
    hashes = ('executable_sha256', 'model_sha256', 'tokenizer_sha256')
    if (type(manifest['version']) is not int or manifest['version'] != 1 or manifest['model_bytes'] != 1192099840
            or any(not re.fullmatch('[0-9a-f]{64}', manifest[name]) for name in hashes)
            or any(not re.fullmatch('[0-9a-f]{96}', pcrs[name]) or pcrs[name] == '0' * 96
                   for name in ('PCR0', 'PCR1', 'PCR2'))):
        return False
    # package.prepare creates the manifest in this order. package.policy
    # preserves its order and emits PCR0, PCR1 and PCR2 after the manifest.
    body = {'manifest': {name: manifest[name] for name in (
        'version', *hashes, 'model_bytes')},
        'pcr0': pcrs['PCR0'], 'pcr1': pcrs['PCR1'], 'pcr2': pcrs['PCR2']}
    return len(raw) == 675 and raw == (json.dumps(body, indent=2) + '\n').encode('ascii')
