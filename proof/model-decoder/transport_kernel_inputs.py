"""Bind three recorded HOL kernel replays and their machine-code premises to this service image."""

import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import IMAGES, ROOT, integration
from kv_lifetime_machine import require


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def kernel_inputs(elf, digest, receipts):
    group = ROOT / "experiments/static-sha256"
    result = {}
    for name, path in zip(
        ("stream-methods", "primitive", "aead-auth"), receipts, strict=True
    ):
        saved = (group / (name + "-evidence.json")).read_bytes()
        summary = json.loads(saved)
        published = summary.get("kernel_replay", summary)
        raw = path.read_bytes()
        require(
            sha(raw) == published["receipt_sha256"],
            "unexpected " + name + " HOL receipt",
        )
        hol = json.loads(raw)
        require(
            hol["passed"] is True
            and hol["elf_sha256"] == summary["elf_sha256"] == IMAGES[0],
            "different original theorem image",
        )
        kernel_sha = hol["logs"]["kernel.log"]
        require(
            kernel_sha == published["kernel_log_sha256"]
            and any(
                sha(f.read_bytes()) == kernel_sha
                for f in path.parent.glob("*/kernel.log")
            ),
            "kernel transcript differs for " + name,
        )
        statements = hol["theorems"]
        fingerprints = {k: sha(v.encode()) for k, v in statements.items()}
        aggregate = sha(
            json.dumps(statements, sort_keys=True, separators=(",", ":")).encode()
        )
        if name == "aead-auth":
            require(
                list(statements) == summary["closed_theorems"]
                and aggregate == summary["closed_statements_sha256"],
                "detached authentication statement mismatch",
            )
        else:
            require(
                fingerprints
                == published.get(
                    "statement_sha256", published.get("all_statements_sha256")
                ),
                "different HOL theorem statements for " + name,
            )
        layout = hol["layout"]
        snapshots = {
            Path(f).stem: v
            for f, v in hol["verified_files"].items()
            if f.endswith(".bin")
        }
        require(
            snapshots == {n: v["sha256"] for n, v in layout.items()},
            "unaccounted native snapshot in " + name,
        )
        with tempfile.TemporaryDirectory() as tmp:
            data = integration.bind_code(elf, Path(tmp), digest, layout)
        constants = hol.get("linked_constants", {})
        for key, item in constants.items():
            relro = item["relro"]
            blob = integration.native.elf._linked_data(
                data,
                int(item["address"], 16),
                item["bytes"],
                6 if relro else 4,
                relro=relro,
            )
            require(sha(blob) == item["sha256"], "wrong linked constant " + key)
        result[name] = {
            "receipt_sha256": sha(raw),
            "kernel_log_sha256": kernel_sha,
            "checked_statements": len(statements),
            "statements_sha256": aggregate,
            "evidence_sha256": sha(saved),
            "exact_symbols": len(layout),
            "exact_data_regions": len(constants),
        }
    return result
