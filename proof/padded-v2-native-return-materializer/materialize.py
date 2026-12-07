"""Materialize protected release timing artifacts from a signed original V2 return."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess

PROOF = Path(__file__).resolve().parents[1]
RELEASE = PROOF / "padded-v2-serial-release-bound"
NATIVE = runpy.run_path(str(RELEASE / "native_return_timing.py"))
TIMING = runpy.run_path(str(RELEASE / "timing_audit.py"))
PACKAGE = runpy.run_path(str(PROOF / "padded-v2-route-witness-packager/pack.py"))
PRICING = PACKAGE["PRICING"]
REGULAR_FILE = PACKAGE["REGULAR_FILE"]
READ_PIN = NATIVE["CUT"]["read_pin"]
FORMAT = "fv-zdr/padded-v2-native-return-materialization/v1"


def snapshot_route(source, route_pin, stage, header=False):
    original = READ_PIN(source, route_pin, PACKAGE["MANIFEST_LIMIT"], PRICING, REGULAR_FILE)
    route = json.loads(original, object_pairs_hook=PRICING.unique)
    PRICING.fields(route, ("format", "enrollment", "files"), "signed serial route witness")
    if route["format"] != PACKAGE["ROUTE"]["FORMAT"]:
        raise ValueError("unexpected signed serial route witness")
    _, limits = PACKAGE["source_limits"]()
    files = route["files"]
    if type(files) is not dict or not files.keys() <= limits.keys():
        raise ValueError("wrong source files for the signed serial route witness")
    if not header and not {"authorized_return", "response_frame"} <= files.keys():
        raise ValueError("native timing materialization needs a committed return and response frame")
    PACKAGE["store"](stage, original)
    for role, pin in files.items():
        raw = READ_PIN(source, pin, limits[role], PRICING, REGULAR_FILE)
        PACKAGE["store"](stage, raw)


def write_materialization(stage, route_pin, selection=None):
    reconstructed = NATIVE["reconstruct"](route_pin, stage, PRICING, REGULAR_FILE, selection=selection)
    sample = reconstructed["sample"]
    for role, raw in reconstructed["artifacts"].items():
        if PACKAGE["store"](stage, raw) != sample[role]:
            raise ValueError("reconstructed timing artifact differs from the verified native digest")
    descriptor = reconstructed["descriptor"]
    native_return = PACKAGE["store"](stage, PRICING.canonical(descriptor))
    report = {
        "format": FORMAT, "route_witness_sha256": route_pin,
        "public_sha256": sample["public_sha256"], "ticket": sample["ticket"],
        "unsigned_sample": {
            **{name: sample[name] for name in TIMING["SAMPLE_FIELDS"]},
            "native_return_sha256": native_return,
        },
    }
    return PACKAGE["store"](stage, PRICING.canonical(report))


def materialize(source, route_pin, output, *, header_selection=None):
    """Publish a self-contained new protected package and return the draft digest."""
    with PACKAGE["protected_stage"](output, ".return-materialization-") as stage:
        if header_selection is not None:
            NATIVE["validate_descriptor"](header_selection, PRICING)
            if header_selection["format"] != NATIVE["HEADER_FORMAT"] or header_selection["route_witness_sha256"] != route_pin:
                raise ValueError("header selection requires the original route and public-header timing format")
        snapshot_route(source, route_pin, stage, header=header_selection is not None)
        pin = write_materialization(stage, route_pin, header_selection)
    return pin


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, help="protected digest-named route sources")
    cli.add_argument("route_witness_sha256", help="independently selected signed route digest")
    cli.add_argument("output", type=Path, help="new package under an owner-only parent directory")
    cli.add_argument("--header-selection", type=Path, help="protected public-header timing descriptor")
    args = cli.parse_args()
    try:
        selection = None
        if args.header_selection is not None:
            selection = json.loads(PACKAGE["read_bounded"](args.header_selection, 65_536), object_pairs_hook=PRICING.unique)
            PRICING.fields(selection, ("format", "route_witness_sha256", "current_request", "current_lane"),
                           "public-header timing selection")
        print(materialize(args.source, args.route_witness_sha256, args.output, header_selection=selection))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        cli.exit(1, str(error) + "\n")
