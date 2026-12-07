"""Compose the revised BF16 projection, normalization and rotation proofs."""
import argparse
from pathlib import Path

from check_matvec import check as matrix
from check_norm import check as norm
from check_rotary import check as rotary
from check_stack_wipe import memset_body
from check_sqrt_value import check as sqrt_value
from check_weight_slices import check as dispatch
from check_wipe import check as wipe
from compare_stack_wipe import compare


def check(original, revised, z3):
    compare(original,revised)
    if memset_body(original,0xa3e2a) != memset_body(revised,0xa3e3a):
        raise ValueError("revised memset differs from the checked byte range")
    wipe(original,z3)
    matrix(original,z3)
    sqrt_value(original,z3)
    norm(original)
    dispatch(revised)
    rotary(revised)
    print("BF16 query and key projections, scale slices, normalized heads and rotary outputs composed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original",type=Path)
    cli.add_argument("revised",type=Path)
    cli.add_argument("z3",type=Path)
    args = cli.parse_args()
    check(args.original,args.revised,args.z3)
