"""HOL sources and exact two-draw byte-level targets for the collision count."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEOREMS = (
    'RFC7748_INDEX_REMAINDERS', 'RFC7748_FIXED_BASE_BYTE_CLASSIFICATION',
    'RFC7748_REFLECTED_PAIR_SET', 'RFC7748_REFLECTED_PAIR_COUNT',
    'RFC7748_FIXED_BASE_COLLISION_COUNT', 'RFC7748_SEED_DIGIT_VALUES',
    'RFC7748_SEED_INDEX_INVERSES', 'RFC7748_SEED_INDEX_FIBRE', 'RFC7748_COUNT_DISJOINT_FIBRES',
    'RFC7748_SEED_PAIR_FIBRE', 'RFC7748_SEED_PAIR_EVENT_COUNT', 'RFC7748_RAW_PUBLIC_BYTE_COLLISION_COUNT',
    'RFC7748_RAW_SEED_ENCODING', 'RFC7748_SEED_BYTELIST_EVENT_COUNT',
    'RFC7748_TWO_DRAW_BYTE_COLLISION_COUNT', 'RFC7748_TWO_DRAW_BYTE_SAMPLE_SPACE',
    'RFC7748_TWO_DRAW_BYTE_COLLISION_PROBABILITY',
)
LADDER_THEOREMS = ('DALEK_FIXED_BASE_RAW_BYTE_VALUE', 'DALEK_TWO_DRAW_BYTE_COLLISION_EVENT',
                   'DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY')


def probability_target(theorem, coordinate):
    first = coordinate.format(seed='a')
    second = coordinate.format(seed='b')
    return rf"""
let () =
  let target = `&(CARD {{(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
      bytelist_of_num 32 ({first}) = bytelist_of_num 32 ({second})}}) /
    &(CARD {{(a:byte list,b:byte list) | LENGTH a=32 /\ LENGTH b=32}}) =
    &(2 EXP 251 + 27742317777372353535851937790883648493 + 1) / &((2 EXP 251) EXP 2)` in
  if not (aconv (concl {theorem}) target) then
    failwith "The two-draw probability differs from the required 32-byte event and sample space";;
"""


def select(candidate_ladder):
    sources = [HERE / 'rfc7748_collision_count.ml']
    names = THEOREMS
    expected = probability_target(THEOREMS[-1], 'rfcx25519(num_of_bytelist {seed},9)')
    if candidate_ladder:
        sources.append(HERE / 'rfc7748_ladder_count.ml')
        names += LADDER_THEOREMS
        expected += probability_target(LADDER_THEOREMS[-1],
            'x25519_rfc7748_value (word(num_of_bytelist {seed})) (word 9)')
    return sources, names, expected
