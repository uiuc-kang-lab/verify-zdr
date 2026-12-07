"""Compare two public NFC-equivalent test inputs through the pinned direct reference."""
import argparse
from contextlib import ExitStack
import hashlib
from pathlib import Path
import subprocess

import addressed_reference as reference
from check_arm64_direct_checkpoint import ARM_SHA
from mailbox_placement import CHECKPOINT_BYTES, sealed_image


def check(binary, weights):
    pin, size = reference.digest_size(binary)
    if pin not in reference.REFERENCE_BUILDS and pin != ARM_SHA:
        raise ValueError("expected an enrolled reference binary")
    with ExitStack() as stack:
        code = stack.enter_context(reference.sealed_reference(binary, size, pin))
        model = stack.enter_context(sealed_image(weights, CHECKPOINT_BYTES, reference.WEIGHTS, "qwen-binding-control"))
        prompts = ["é".encode(), "e\u0301".encode(), b"e"]
        requests = [subprocess.run([binary,"encode-input"],input=prompt,
                    capture_output=True,check=True,timeout=20,**reference.executable_options(code)).stdout
                    for prompt in prompts]
        if any(len(body)!=1052 for body in requests) or requests[0]!=requests[1] or requests[0]==requests[2]:
            raise ValueError("unexpected encoded request comparison")
        records = [reference.prepare_record(binary, weights, prompt, code, model) for prompt in prompts[:2]]
        if records[0]!=records[1]:
            raise ValueError("different evaluated records for the shared request")
        return hashlib.sha256(requests[0]).hexdigest(), records[0].hex()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("model", type=Path)
    options = parser.parse_args()
    digest, record = check(options.reference, options.model)
    print(f"shared request SHA-256 {digest}\nshared record {record}")
