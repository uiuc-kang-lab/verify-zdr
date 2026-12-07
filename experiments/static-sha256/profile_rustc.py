#!/usr/bin/env python3
"""Give the release build the compiler identities observed on the proof ELF."""
import json
import os
from pathlib import Path
import sys

compiler, *args = sys.argv[1:]
profile = json.loads(Path(__file__).with_name("service-profile.json").read_text())
if "--crate-name" in args and "--target" in args and args[args.index("--target") + 1] == profile["target"]:
    crate = args[args.index("--crate-name") + 1]
    metadata = profile["crate_metadata"].get(crate)
    if metadata:
        args = ["metadata=" + metadata if arg.startswith("metadata=") else arg for arg in args]

manifest = Path(os.environ.get("CARGO_MANIFEST_DIR", "/"))
for current, recorded in ((os.environ["ZDR_PROFILE_SOURCE"], profile["source_path"]),
                          (os.environ["CARGO_HOME"], profile["cargo_home_path"])):
    if current != recorded and manifest.is_relative_to(current):
        args.append("--remap-path-prefix=" + current + "=" + recorded)
        break
os.execv(compiler, [compiler, *args])
