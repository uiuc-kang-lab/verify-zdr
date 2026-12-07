"""Bind the two model-loader hash calls and replay the linked SHA-256 result."""
import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

import vectors
import check_integration as integration
import arm_model

HERE = vectors.HERE
LOCAL = ("digest.ml", "blocks.ml", "padding.ml", "length.ml", "message.ml")
IMPORTED = (
    "CANDIDATE_SHA256_COMPRESS_BLOCKS", "CANDIDATE_MEMSET_BOUNDED_ZERO",
    "SHA256_MESSAGE_PADDED_RESULT", "SHA256_DIGEST_VALUE",
)
EXPORTS = (
    "OWNED_DIGEST_RETURN", "OWNED_DIGEST_BLOCK_COUNT", "OWNED_DIGEST_ENTER_BLOCKS",
    "OWNED_DIGEST_ZERO_MARK", "OWNED_DIGEST_ZERO_LENGTH", "OWNED_DIGEST_ALIGNED_MESSAGE",
    "OWNED_DIGEST_LAST_COPY_CALL", "OWNED_DIGEST_EMPTY_COPY", "OWNED_DIGEST_BLOCK_MESSAGE",
    "OWNED_LOADER_PRODUCTION_RESULT", "OWNED_LOADER_PRODUCTION_LAYOUT",
)


def replay(args, work):
    bindings = {}
    for role in vectors.IMAGES:
        dest = work / role
        dest.mkdir()
        bindings[role] = vectors.bind(getattr(args, role), role, dest)
    for key in bindings["candidate"]:
        name = key + ".bin"
        if (work / "candidate" / name).read_bytes() != (work / "framed" / name).read_bytes():
            raise ValueError(f"the two images have different {key} instructions")
    integration.bind(args.candidate, work, vectors.IMAGES["candidate"])
    (work / "owned_digest.bin").write_bytes((work / "candidate/owned_digest.bin").read_bytes())
    clear = integration.write_clear_proof(work)
    profile = integration.SOURCES[:integration.SOURCES.index("result_bytes.ml") + 1]
    sources = [clear, work / "reset.ml", *(integration.HERE / f for f in profile), *(HERE / f for f in LOCAL)]
    variables = dict(integration.VARIABLES, owned_digest="ZDR_MODEL_DIGEST_BIN")
    inputs = [
        *sources, args.candidate, args.framed, Path(__file__), Path(vectors.__file__),
        HERE / "layout.json", Path(integration.__file__), integration.LAYOUT, Path(arm_model.__file__),
        arm_model.PATCH, arm_model.LOCK, integration.HERE / "prepare_reset.py",
        integration.ROOT / "proof/native-wipe/clear_bytes.ml", *work.glob("**/*.bin"),
    ]
    files = {str(p.resolve()): integration.native.sha(p) for p in inputs}
    result = integration.replay_kernel(args.tools, work, args.fetch, args.timeout, files,
                                      sources, IMPORTED + EXPORTS, variables, model=arm_model)
    result.update(images=vectors.IMAGES, bindings=bindings, checked_lengths="64*k for 0 < k and 64*k < 2^63",
                  production_bytes=1192099840, production_return_pc="0xb0bb8c")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("candidate", "framed"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--tools", required=True, type=Path, help="private verifier tool cache")
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--timeout", type=int, default=10800)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=args.output.resolve(), prefix="proof-"))
    try:
        result = replay(args, work)
    except (OSError, ValueError, RuntimeError) as exc:
        result = {"passed": False, "error": str(exc), "work": str(work)}
    with tempfile.NamedTemporaryFile("w", dir=args.output, delete=False) as output:
        json.dump(result, output, indent=2)
        output.write("\n")
    os.replace(output.name, args.output / "receipt.json")
    print(f"Owned model SHA-256 replay passed={result['passed']} ({args.output / 'receipt.json'})")
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
