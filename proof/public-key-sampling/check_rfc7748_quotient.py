#!/usr/bin/env python3
"""Replay the fixed-base sign quotient for HOL Light's numerical RFC 7748 function."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'experiments/static-sha256'))
import check_integration as integration

ARTICLE = HERE / 'rfc7748_quotient.ml'
ENCODING = HERE / 'rfc7748_quotient_bytes.ml'
THEOREMS = ('FIXED_BASE_AFFINE_FIBRE', 'FIXED_BASE_XMAP_FIBRE',
            'FIXED_BASE_NUMERICAL_ACTION', 'FIXED_BASE_ENCODING_EQUALITY',
            'FIXED_BASE_GROUP_SIGNS', 'FIXED_BASE_COPRIME_EIGHT', 'FIXED_BASE_CLAMPED_POINT',
            'FIXED_BASE_RING_ONE', 'FIXED_BASE_CURVE_FIBRE', 'FIXED_BASE_ALREADY_CLAMPED',
            'RFC7748_FIXED_BASE_SIGN_QUOTIENT', 'RFC7748_FIXED_BASE_REMAINDERS',
            'RFC7748_FIXED_BASE_INPUT_INDEX', 'RFC7748_RAW_FIXED_BASE_REMAINDERS',
            'RFC7748_FIXED_BASE_ORDER', 'RFC7748_FIXED_BASE_FIELD_BOUND', 'RFC7748_FIXED_BASE_BYTE_EQUALITY',
            'RFC7748_FIXED_BASE_ENCODED_QUOTIENT', 'RFC7748_RAW_BYTE_FIXED_BASE_REMAINDERS',
            'RFC7748_FIXED_BASE_SIGN_WITNESSES')
EXPECTED = r"""
let () =
  let expected = `!i j. i < 2 EXP 251 /\ j < 2 EXP 251 ==>
      (rfcx25519(8*(2 EXP 251+i),9) = rfcx25519(8*(2 EXP 251+j),9) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)` in
  if not (aconv (concl RFC7748_FIXED_BASE_REMAINDERS) expected) then
    failwith "RFC 7748 sign quotient differs from the two required remainder tests";
  let raw = `!s t.
      let i = (s MOD 2 EXP 254) DIV 8 in
      let j = (t MOD 2 EXP 254) DIV 8 in
      (rfcx25519(s,9) = rfcx25519(t,9) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)` in
  if not (aconv (concl RFC7748_RAW_FIXED_BASE_REMAINDERS) raw) then
    failwith "RFC 7748 raw inputs differ from the required clamp and quotient";
  let encoded = `!i j. i < 2 EXP 251 /\ j < 2 EXP 251 ==>
      (bytelist_of_num 32
         (rfcx25519(num_of_bytelist(bytelist_of_num 32 (8*(2 EXP 251+i))),9)) =
       bytelist_of_num 32
         (rfcx25519(num_of_bytelist(bytelist_of_num 32 (8*(2 EXP 251+j))),9)) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)` in
  if not (aconv (concl RFC7748_FIXED_BASE_ENCODED_QUOTIENT) encoded) then
    failwith "Encoded scalar or public-key equality differs from the required byte statement";;
"""


def replay(tools, output, fetch, timeout, candidate_ladder=False, collision_count=False, bytecode=False):
    native = integration.native
    tools.mkdir(parents=True, exist_ok=True)
    output.mkdir(parents=True, exist_ok=True)
    with (tools / '.native-wipe.lock').open('a') as tools_lock, (output / '.quotient.lock').open('a') as output_lock:
        for lock in (tools_lock, output_lock):
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        receipt = output / 'receipt.json'
        receipt.unlink(missing_ok=True)
        work = Path(tempfile.mkdtemp(prefix='proof-', dir=output))
        statement = work / 'expected.ml'
        sources = [ARTICLE, ENCODING]
        names = THEOREMS
        expected = EXPECTED
        extra_inputs = []
        if candidate_ladder:
            import ladder_sources
            extra_sources, extra_inputs = ladder_sources.prepare(work)
            sources.extend(extra_sources)
            names += ladder_sources.THEOREMS
            expected += ladder_sources.EXPECTED
        if collision_count:
            import collision_sources
            count_articles, count_names, count_expected = collision_sources.select(candidate_ladder)
            sources.extend(count_articles)
            extra_inputs.extend([Path(collision_sources.__file__), *count_articles])
            names += count_names
            expected += count_expected
        statement.write_text(expected)
        inputs = [ARTICLE, ENCODING, ROOT / 'tee/boundary/src/public_key_sampling.rs', statement, Path(__file__), Path(integration.__file__),
                  Path(native.__file__), Path(native.reuse.__file__), Path(sys.executable).resolve(),
                  ROOT / 'proof/crypto-reuse/curves/lock.json']
        records = {str(p): native.sha(p) for p in [*inputs, *extra_inputs]}
        if bytecode:
            import stock_bytecode
            result = stock_bytecode.replay(native, tools, work, fetch, timeout, records,
                                           [*sources, statement], names)
        else:
            result = integration.replay_kernel(tools, work, fetch, timeout, records,
                                               [*sources, statement], names, {})
        result.update(numerical_rfc7748=True, canonical_little_endian_encoding=True,
                      native_fixed_base_proved=False)
        if candidate_ladder:
            result['candidate_fixed_base_ladder_matches_rfc7748'] = True
        if collision_count:
            result['uniform_two_draw_byte_collision_probability'] = True
        temp = receipt.with_suffix('.tmp')
        temp.write_text(json.dumps(result, indent=2) + '\n')
        os.replace(temp, receipt)
        return receipt


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--tools', type=Path, required=True)
    p.add_argument('--output', type=Path, default=ROOT / 'target/rfc7748-quotient')
    p.add_argument('--fetch', action='store_true')
    p.add_argument('--candidate-ladder', action='store_true',
                   help='also compare the linked service proof’s exact ladder definition to RFC 7748 at base 9')
    p.add_argument('--collision-count', action='store_true',
                   help='count all ordered pairs of raw 32-byte inputs with equal canonical public bytes')
    p.add_argument('--bytecode', action='store_true',
                   help='compile the complete HOL proof to stock OCaml bytecode in a new process')
    p.add_argument('--timeout-seconds', type=int, default=14400)
    a = p.parse_args()
    tools, output = a.tools.resolve(), a.output.resolve()
    if tools.is_relative_to(output) or output.is_relative_to(tools) or a.timeout_seconds <= 0:
        p.error('choose separate tools and output directories and a positive timeout')
    try:
        print(replay(tools, output, a.fetch, a.timeout_seconds, a.candidate_ladder, a.collision_count, a.bytecode), flush=True)
    except (OSError, RuntimeError, ValueError) as error:
        raise SystemExit(f'RFC 7748 quotient verification failed: {error}')
