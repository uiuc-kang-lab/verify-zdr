#!/usr/bin/env python3
"""Check fixed-base public-key collision counting on clamped NSM tapes."""
import re
import shutil
import tempfile
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/public-key-sampling'))
spec = importlib.util.spec_from_file_location('signed_checker', HERE.parent / 'signed-report/check.py')
signed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(signed)
signed.OUT = signed.gate.OUT = OUT
MODULE = 'public_key_sampling'
CONTROLS = {
    'shift-the-low-scalar-bits': ('8*(k%32)', '4*(k%32)', 'decode_index'),
    'reverse-the-middle-bytes': ('finite::bytes((k/32)%m,30).reverse()', 'finite::bytes((k/32)%m,30)', 'decode_index'),
    'forget-the-second-sign': ('a%order()==b%order() || (a+b)%order()==0', 'a%order()==b%order()', 'classify'),
    'drop-last-alias': ('{alphabet()+offset()+1}', '{alphabet()+offset()}', 'pair_reverse'),
    'identify-all-diagonal-pairs': ('if i==j {i} else', 'if i==j {0} else', 'pair_reverse'),
    'collapse-collision-positions': ('{finite::pairs(j)+i}', '{finite::pairs(j)}', 'position_unique'),
    'discard-surplus-coordinate': ('clamp::mask_index(fill::selected(extra,raw),extra.len()),fill::index(extra,raw))',
        'clamp::mask_index(fill::selected(extra,raw),extra.len()),0)', 'raw_bound'),
    'attribute-all-epochs-to-first-key': ('c.log[i].key@==public(sampled_bytes(extra,raw,draws[i] as int))',
        'c.log[i].key@==public(sampled_bytes(extra,raw,0))', 'monitored_reuse'),
    'ignore-second-tape-coordinate': ('raw_coordinates(public,extra,first_tape)==raw_coordinates(public,extra,second_tape)',
        'raw_coordinates(public,extra,first_tape)==raw_coordinates(public,extra,first_tape)', 'monitored_injection'),
}
REUSE_CONTROLS = {
    'forget-removed-seed-bits': (
        '(pair * finite::power(32, extra.len()) + bits)',
        '(pair * finite::power(32, extra.len()))', 'digits'),
    'omit-one-weight-bucket': (
        'mass(rs, below(public, extra, k)) + mass(rs, at(public, extra, k))',
        'mass(rs, below(public, extra, k))', 'next_bucket'),
    'cap-only-winning-histories': (
        '|r:Row| r.raw == raw', '|r:Row| r.raw == raw && r.distinct_draws', 'shared_tape'),
    'forget-schedule-probability': (
        'ordered_pairs: m.total * q * ((q-1) as nat)',
        'ordered_pairs: q * ((q-1) as nat)', 'batch_bound'),
    'drop-previous-schedule-pairs': (
        'ordered_pairs: old.ordered_pairs + last.ordered_pairs',
        'ordered_pairs: last.ordered_pairs', 'public_mixture'),
    'drop-repeated-enrollment-charge': (
        'mass(rs, repeated()) + mass(rs, distinct())\n    }),',
        'mass(rs, distinct())\n    }),', 'split'),
}


def verify(source, log, flags):
    command = ["bash", "-c", 'source scripts/env.sh && exec "$ZDR_VERUS" "$@"', "verus",
               "--num-threads", "1", "--crate-type", "lib", "--triggers-mode", "silent",
               *flags, str(source / "lib.rs")]
    with log.open("w") as output:
        run = subprocess.run(command, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, timeout=1800)
    message = log.read_text()
    summary = re.search(r"^verification results:: (\d+) verified, (\d+) errors?", message, re.M)
    if summary is None:
        raise ValueError(f"Missing Verus summary in {log}")
    return run.returncode, message, int(summary[1]), int(summary[2])


def rejected(name, old, new, function, *, module_name=MODULE):
    with tempfile.TemporaryDirectory(prefix="zdr-public-key-sampling-") as tmp:
        source = Path(tmp) / "src"
        shutil.copytree(signed.SRC, source)
        module = source / (module_name + ".rs")
        module.write_text(signed.replace(module.read_text(), old, new))
        log = OUT / (name + ".log")
        code, text, _, errors = verify(source, log, ["--verify-only-module", module_name,
                                                   "--verify-function", function])
        if (code == 0 or errors != 1 or str(module) + ":" not in text
                or not re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$", text, re.M)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", text, re.I)):
            raise ValueError(f"Expected the target theorem to reject {name}. See {log}")
        print(f"Rejected {name}", flush=True)
        return {"function": function, "log_sha256": signed.gate.digest(log)}



def inputs():
    files = [*signed.SRC.glob('*.rs'), Path(__file__), Path(signed.__file__), Path(signed.gate.__file__),
             ROOT/'tee/nitro/src/nsm.rs', ROOT/'tee/src/noise.rs', ROOT/'tee/Cargo.lock', ROOT/'scripts/env.sh']
    return {str(p.relative_to(ROOT)): signed.gate.digest(p) for p in files}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    receipt = OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before = inputs()
    print('Checking the complete boundary crate', flush=True)
    log = OUT / "boundary.log"
    code, _, count, errors = verify(signed.SRC, log, ["--no-cheating"])
    if code != 0 or count == 0 or errors != 0:
        raise ValueError(f"Boundary verification failed. See {log}")
    proof = {"verified": count, "errors": errors, "log_sha256": signed.gate.digest(log)}
    controls = {name: rejected(name, *control) for name, control in CONTROLS.items()}
    controls.update({name: rejected(name, *control, module_name='responder_reuse')
                     for name, control in REUSE_CONTROLS.items()})
    if before != inputs():
        raise ValueError('Proof inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1, 'inputs':before, 'verus':proof, 'semantic_controls':controls},
        sort_keys=True, indent=2)+'\n')
    print(f'{proof["verified"]} verified, {len(controls)} semantic controls rejected. {os.path.relpath(receipt, ROOT)}', flush=True)


if __name__ == '__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise SystemExit(f'Public-key sampling check failed: {error}')
