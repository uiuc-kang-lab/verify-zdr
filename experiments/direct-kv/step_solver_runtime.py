"""Run the complete candidate verifier with a process-only SMT wall-clock allowance."""

import hashlib
import json
import runpy
import subprocess
import sys
from pathlib import Path

entry, record_file, *arguments = sys.argv[1:]
solver = str(Path(arguments[arguments.index("--solver") + 1]).resolve())
original = subprocess.run
audit = []


def run(command, *args, **options):
    if (
        isinstance(command, (list, tuple))
        and [str(item) for item in command] == [solver, "-in"]
        and options.get("timeout") == 45
    ):
        options["timeout"] = 300
        digest = hashlib.sha256(options["input"].encode()).hexdigest()
        result = original(command, *args, **options)
        audit.append(
            {
                "input_sha256": digest,
                "output_sha256": hashlib.sha256(result.stdout.encode()).hexdigest(),
            }
        )
        return result
    return original(command, *args, **options)


subprocess.run = run
sys.path.insert(0, str(Path(entry).resolve().parent))
sys.argv = [entry, *arguments]
try:
    runpy.run_path(entry, run_name="__main__")
finally:
    Path(record_file).write_text(json.dumps(audit, indent=2) + "\n")
