#!/usr/bin/env python3
"""Run public real-model request-history tests; this is not a proof or TEE run."""
import json
from pathlib import Path
import platform
import subprocess
from qwen_provenance import verify_assets

ROOT = Path(__file__).resolve().parents[1]
executable = ROOT / 'target/release/examples/qwen_isolation'
provenance = verify_assets(executable)
out = ROOT / 'target/qwen-isolation'
out.mkdir(parents=True, exist_ok=True)
report_path = out / 'report.json'
report_path.unlink(missing_ok=True)
subprocess.run([str(executable), str(ROOT / '.tools/qwen3/weights.f32'),
                str(report_path)], check=True)
report = json.loads(report_path.read_text())
if report.get('passed') is not True or report.get('comparisons') != 9:
    raise SystemExit('real-model history checks did not pass')
report.update(provenance=provenance, platform=platform.platform(),
    scope='Runtime equality of response bytes, completion/error and cancellation polls '
          'on nine histories, plus designated-buffer cleanup; not exhaustive noninterference.')
report_path.write_text(json.dumps(report, indent=2) + '\n')
