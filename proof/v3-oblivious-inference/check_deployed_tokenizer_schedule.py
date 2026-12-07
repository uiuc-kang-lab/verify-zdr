"""Compare the ordered tokenizer libc arguments on the reference and stack-wire clients."""
import argparse
from pathlib import Path

from check_genuine_frame import DIRECT_CLIENT
from check_record_normalization import specialized
from check_record_request_native import symbols
from check_tokenizer_libc_schedule import check, output_displacements
from compare_response_decoder import Image

STACK_WIRE_CLIENT = "e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43"


def schedule(path, digest):
    image = Image(path, digest)
    code = symbols(image)

    def kernel(name):
        return specialized(image, code, name)

    rows = check(image, kernel, kernel("9v3_prompt12prepare_read"), kernel("15encode_selected"))
    displacement = output_displacements(image, kernel("16canonical_record7prepare"))
    return rows, displacement


def check_body(path):
    from check_admitted_ordering import check_tokenizer_body
    from check_refused_records import check as check_records

    image = Image(path, STACK_WIRE_CLIENT)
    code = symbols(image)

    def prepare_callers(image, code):
        # Check each request role's actual call target and output argument.
        output_displacements(image, code("16canonical_record7prepare"))

    record = check_records(image, code, prove_utf8=True, client_entries=prepare_callers)
    check_tokenizer_body(image, code, record, direct_framed=True)


def compare(reference, deployed):
    rows, displacement = schedule(reference, DIRECT_CLIENT)
    actual, actual_displacement = schedule(deployed, STACK_WIRE_CLIENT)
    if len(rows) != 800 or actual != rows or actual_displacement != displacement:
        raise ValueError("different tokenizer libc call order or relative buffer layout")
    print("800 ordered tokenizer calls and both request buffer offsets match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("deployed", type=Path)
    args = parser.parse_args()
    compare(args.reference, args.deployed)
    check_body(args.deployed)
