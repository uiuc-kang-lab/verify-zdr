"""Replay the production SHA call and the loader's 32-byte approval decision."""
import argparse
import json
import os
from pathlib import Path
from runpy import run_path
import sys
import tempfile

import vectors
import arm_model
import check_integration as integration

HERE = vectors.HERE
BASE = run_path(str(HERE / "check.py"))
LOCAL = ("caller_sha.ml", "caller_accept.ml", "caller_compare.ml", "caller_result.ml")
EXPORTS = (
    "OWNED_DIGEST_BLOCK_BANKED", "OWNED_LOADER_SHA_CALL", "OWNED_LOADER_EQUAL_RETURN",
    "OWNED_LOADER_DIGEST_DECISION", "OWNED_LOADER_SHA256_ACCEPT",
    "OWNED_LOADER_SHA256_POLICY_DECISION", "OWNED_LOADER_SHA256_LAYOUT_WITNESS",
    "OWNED_LOADER_RELEASE_CHECKPOINT",
)
LOADER = vectors.ROOT / "proof/model-decoder/owned-loader-evidence.json"
PROVIDER = HERE / "evidence.json"


def inputs(candidate, framed, work):
    loader, provider = (json.loads(p.read_bytes()) for p in (LOADER, PROVIDER))
    proofs = {}
    for role, elf in (("candidate", candidate), ("framed", framed)):
        selection = "original" if role == "candidate" else role
        dest = work / role
        dest.mkdir()
        entries = vectors.bind(elf, role, dest)
        row = loader["images"][selection]
        digest = provider["vectors"][role]
        if (row["elf_sha256"] != digest["elf_sha256"] or row["elf_sha256"] != vectors.IMAGES[role]
                or loader["linked_code_sha256"]["artifact_load"] != entries["loader"]["sha256"]
                or loader["model"] != {"bytes": digest["production_bytes"], "sha256": digest["production_sha256"]}):
            raise ValueError("digest and caller proofs have different native inputs")
        proofs[selection] = {
            "service_sha256": row["elf_sha256"], "loader_static_sha256": row["full_static_report_sha256"],
            "provider_role": role,
            "approved_digest_le_word": hex(int.from_bytes(bytes.fromhex(loader["model"]["sha256"]), "little")),
        }
    for filename in ("owned_digest.bin", "loader.bin", "compress256.bin", "memcpy.bin", "memset.bin"):
        data = (work / "candidate" / filename).read_bytes()
        if data != (work / "framed" / filename).read_bytes():
            raise ValueError("service native proofs require different code for " + filename)
        (work / filename).write_bytes(data)
    return proofs


def replay(args):
    args.output.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="proof-", dir=args.output.resolve()))
    images = inputs(args.candidate, args.framed, work)
    integration.bind(args.candidate, work, vectors.IMAGES["candidate"])
    profile = integration.SOURCES[:integration.SOURCES.index("result_bytes.ml") + 1]
    sources = [integration.write_clear_proof(work), work / "reset.ml", *(integration.HERE / f for f in profile),
               *(HERE / f for f in (*BASE["LOCAL"], *LOCAL))]
    files = {str(p.resolve()): integration.native.sha(p) for p in [
        args.candidate, args.framed, LOADER, PROVIDER, Path(__file__), HERE / "check.py",
        Path(integration.__file__), Path(vectors.__file__), HERE / "layout.json", integration.LAYOUT,
        Path(arm_model.__file__), arm_model.PATCH, arm_model.LOCK, integration.HERE / "prepare_reset.py",
        *sources, *work.glob("**/*.bin"),
    ]}
    variables = dict(integration.VARIABLES, owned_digest="ZDR_MODEL_DIGEST_BIN", loader="ZDR_MODEL_LOADER_BIN")
    record = integration.replay_kernel(args.tools, work, args.fetch, args.timeout, files, sources,
                                       (*BASE["IMPORTED"], *BASE["EXPORTS"], *EXPORTS), variables, model=arm_model)
    record["images"] = images
    return record


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("candidate", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--timeout", type=int, default=10800)
    p.add_argument("--fetch", action="store_true")
    a = p.parse_args()
    try:
        result = replay(a)
    except (OSError, ValueError, RuntimeError) as error:
        result = {"passed": False, "error": str(error)}
    with tempfile.NamedTemporaryFile("w", dir=a.output, delete=False) as temp:
        json.dump(result, temp, indent=2)
        temp.write("\n")
    os.replace(temp.name, a.output / "receipt.json")
    sys.exit(0 if result["passed"] else 1)
