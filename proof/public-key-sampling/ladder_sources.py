"""Select the HOL declarations used by the linked ARM64 ladder theorem."""
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
NATIVE = HERE.parents[1] / 'experiments/static-sha256'
DECLARATIONS = (
    ('dalek_scalar.ml', 'dalek_clamped_scalar'),
    ('dalek_ladder_loop.ml', 'dalek_select_pair'),
    ('dalek_ladder_loop.ml', 'dalek_previous_bit'),
    ('dalek_ladder_loop.ml', 'dalek_ladder_trajectory'),
    ('dalek_ladder_loop.ml', 'DALEK_PREVIOUS_SUCC'),
    ('dalek_ladder_entry.ml', 'DALEK_CLAMPED_ENDPOINTS'),
    ('dalek_ladder_indices.ml', 'DALEK_PREFIX_STEP'),
    ('dalek_differential_math.ml', 'dalek_rfc_sub'),
    ('dalek_differential_math.ml', 'dalek_rfc7748_step'),
    ('dalek_x25519_run.ml', 'x25519_projective'),
    ('dalek_x25519_full.ml', 'x25519_rfc7748_value'),
)


THEOREMS = (
    'EDWARDS_FIXED_CLAMP_VALUE', 'DALEK_STOCK_RFC_SUB', 'DALEK_STOCK_STEP',
    'DALEK_STOCK_DIFF_SYM', 'DALEK_STOCK_ORIENTED_STEP', 'DALEK_STOCK_LADDER_ZERO',
    'DALEK_STOCK_LADDER_BIT', 'DALEK_STOCK_PREFIX_INDEX', 'DALEK_STOCK_PREFIX_SUCC',
    'DALEK_STOCK_TRAJECTORY_FROM_ORIENTATION', 'DALEK_STOCK_TRAJECTORY',
    'DALEK_STOCK_CLAMPED_RANGE', 'DALEK_STOCK_TRAJECTORY_LAST', 'DALEK_STOCK_STEP_BOUNDS',
    'DALEK_STOCK_FINAL_BOUNDS', 'DALEK_STOCK_AFFINE', 'DALEK_STOCK_PROJECTIVE_BASE',
    'DALEK_STOCK_AFFINE_PAIR', 'DALEK_RFC7748_FIXED_BASE_INTEROP', 'DALEK_FIXED_BASE_NONZERO',
    'DALEK_FIXED_BASE_ENCODED_REMAINDERS',
)

EXPECTED = r"""
let () =
  let target = `!raw:int256.
    x25519_rfc7748_value raw (word 9) = rfcx25519(val raw,9)` in
  if not (aconv (concl DALEK_RFC7748_FIXED_BASE_INTEROP) target) then
    failwith "The candidate's fixed-base ladder differs from the required RFC 7748 statement";;
"""


def prepare(work):
    # The enclosing native proof files also contain ARM programs. Import the
    # unchanged top-level definitions and their scalar lemmas for this comparison.
    statements = ['new_type_abbrev("int256",`:(256)word`);;',
                  'let DIMINDEX_256 = DIMINDEX_CONV `dimindex(:256)`;;']
    source_files = []
    for filename, name in DECLARATIONS:
        source = NATIVE / filename
        if source not in source_files:
            source_files.append(source)
        matches = re.findall(r'^let ' + re.escape(name) + r' =.*?;;',
                             source.read_text(), re.MULTILINE | re.DOTALL)
        if len(matches) != 1:
            raise ValueError(f'Expected one HOL declaration for {name} in {source}')
        statements.append(matches[0])
    extracted = work / 'candidate_ladder_definitions.ml'
    extracted.write_text('\n\n'.join(statements) + '\n')
    articles = [extracted, NATIVE / 'edwards_fixed_clamp_value.ml',
                HERE / 'rfc7748_ladder_step.ml', HERE / 'rfc7748_ladder_prefix.ml',
                HERE / 'rfc7748_ladder_result.ml']
    return articles, [Path(__file__).resolve(), *source_files, *articles]
