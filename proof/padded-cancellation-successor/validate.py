"""Validate the receipt-selected successor service on native Linux/AArch64."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORIGINAL = HERE.parent / "padded-cancellation-observer"
RECEIPT = ORIGINAL / "rebuilt-machine-evidence.json"
RECEIPT_SHA256 = "ab40b981d77a91235653ea80169cecc0daad0704446ff9685ce6c1ae4b742ea2"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_pins(pins):
    for name, expected in pins.items():
        if digest((ROOT / name).read_bytes()) != expected:
            raise ValueError(f"input digest mismatch for {name}")


def check_identity(data, expected):
    actual = {"bytes": len(data), "sha256": digest(data)}
    if actual != expected:
        raise ValueError(f"successor identity mismatch: expected {expected}, observed {actual}")


def validate(elf: Path) -> dict:
    receipt_bytes = RECEIPT.read_bytes()
    if digest(receipt_bytes) != RECEIPT_SHA256:
        raise ValueError("successor selection receipt digest mismatch")
    reference = json.loads(receipt_bytes)
    pins = dict(reference["inputs_sha256"])
    pins[str(RECEIPT.relative_to(ROOT))] = RECEIPT_SHA256
    pins[str(Path(__file__).resolve().relative_to(ROOT))] = digest(Path(__file__).read_bytes())
    check_pins(pins)

    expected = reference["observed_elf"]
    with elf.open("rb") as source:
        data = source.read(expected["bytes"] + 1)
    check_identity(data, expected)
    inspect = runpy.run_path(str(ORIGINAL / "machine.py"))["inspect"]
    with tempfile.TemporaryDirectory() as directory:
        # nm and the linked callback harness must see the same authenticated bytes.
        snapshot = Path(directory) / "nitro-service"
        snapshot.write_bytes(data)
        snapshot.chmod(0o400)
        try:
            inspect(snapshot, True)
        except ValueError as exc:
            if str(exc) != "ELF differs from selected unsigned padded service":
                raise
        else:
            raise ValueError("historical selection unexpectedly accepted the successor")
        observed = inspect(snapshot, False)

    for key in ("observed_elf", "selected_reference", "matches_selected_reference", "linked", "cases"):
        if observed[key] != reference[key]:
            raise ValueError(f"successor runtime evidence differs for {key}")
    if any(pins.get(key) != value for key, value in observed["inputs_sha256"].items()):
        raise ValueError("runtime harness used an unpinned or changed input")
    check_pins(pins)
    return {
        **observed,
        "target": "receipt-selected successor unsigned padded service",
        "selection_receipt": str(RECEIPT.relative_to(ROOT)),
        "historical_selection_rejected_successor": True,
        "inputs_sha256": pins,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path, help="unsigned successor nitro-service executable")
    args = cli.parse_args()
    try:
        report = validate(args.elf)
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
    print(json.dumps(report, sort_keys=True, indent=2))
