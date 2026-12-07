"""Replay the already checked public fixture with the exact production binary.

This one-off timing driver does not generate/change reference data. The report
includes this driver's hash and exact commands; source snapshots are observed
at validation time, not attested evidence of a binary's compilation inputs.
"""
import hashlib
import json
from pathlib import Path
import platform
import runpy
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from qwen_provenance import file_sha256, require_same_assets, verify_assets

fixture = ROOT / 'target/qwen-long-context'
destination = ROOT / 'target/arithmetic-integration/production-idle'
destination.mkdir(parents=True, exist_ok=True)
report_path = destination / 'report.json'
report_path.unlink(missing_ok=True)
binary = ROOT / 'target/release/examples/qwen_logits'
provenance = verify_assets(binary)
production_reference = json.loads((ROOT / 'validation/arithmetic-qwen-reference.json').read_text())
assert provenance['executable']['sha256'] == production_reference['provenance']['executable']['sha256']
fixture_report = json.loads((fixture / 'report.json').read_text())
baseline = json.loads((ROOT / 'target/arithmetic-integration/long-context-comparison/report.json').read_text())
assert fixture_report['passed'] and baseline['passed']
require_same_assets(fixture_report['provenance'], provenance)
require_same_assets(baseline['provenance'], provenance)
assert file_sha256(fixture / 'inputs.txt') == fixture_report['reference']['inputs_sha256'] == baseline['input_sha256']
assert file_sha256(fixture / 'positions.txt') == fixture_report['reference']['positions_sha256'] == baseline['positions_sha256']
assert file_sha256(fixture / 'reference.f32') == fixture_report['reference_output_sha256']
baseline_logits = Path(baseline['baseline_command'][3]) / '0.f32'
assert file_sha256(baseline_logits) == baseline['baseline_output_sha256']
(destination / '0.f32').unlink(missing_ok=True)
command = [str(binary), str(ROOT / '.tools/qwen3/weights.f32'), str(fixture / 'inputs.txt'), str(destination), str(fixture / 'positions.txt')]
measure = runpy.run_path(str(ROOT / 'scripts/long-context-qwen.py'), run_name='resource_helper')['measured_run']
resources = measure(command)
positions = fixture_report['reference']['positions']
shape = (len(positions), 151936)
actual = np.fromfile(destination / '0.f32', dtype='<f4').reshape(shape)
reference = np.fromfile(fixture / 'reference.f32', dtype='<f4').reshape(shape)
old = np.fromfile(baseline_logits, dtype='<f4').reshape(shape)
finite = bool(np.isfinite(actual).all() and np.isfinite(reference).all() and np.isfinite(old).all())
reference_difference = np.abs(actual - reference)
old_difference = np.abs(actual - old)
reference_close = finite and bool((reference_difference <= .002 + .0002 * np.abs(reference)).all())
baseline_close = finite and bool((old_difference <= .002 + .0002 * np.abs(old)).all())
reference_top1 = bool(np.array_equal(actual.argmax(-1), reference.argmax(-1)))
baseline_top1 = bool(np.array_equal(actual.argmax(-1), old.argmax(-1)))
report = {
    'passed': reference_close and baseline_close and reference_top1 and baseline_top1,
    'scope': 'Exact preserved production panic=abort binary, same public 2048-token fixture and 10 selected rows; paired sequential host timing, not a statistical performance bound.',
    'platform': platform.platform(), 'provenance': provenance,
    'driver_sha256': file_sha256(Path(__file__)), 'candidate_command': command,
    'input_sha256': file_sha256(fixture / 'inputs.txt'), 'positions_sha256': file_sha256(fixture / 'positions.txt'),
    'reference_output_sha256': file_sha256(fixture / 'reference.f32'),
    'candidate_output_sha256': file_sha256(destination / '0.f32'), 'baseline_output_sha256': file_sha256(baseline_logits),
    'candidate_resources': resources, 'baseline_resources': baseline['baseline_resources'],
    'candidate_over_baseline_elapsed_ratio': resources['elapsed_seconds'] / baseline['baseline_resources']['elapsed_seconds'],
    'tokens': fixture_report['reference']['tokens'], 'selected_positions': positions,
    'atol': .002, 'rtol': .0002, 'reference_all_logits_close': reference_close,
    'baseline_all_logits_close': baseline_close, 'reference_all_top1_equal': reference_top1,
    'baseline_all_top1_equal': baseline_top1, 'reference_max_abs_error': float(reference_difference.max()),
    'baseline_max_abs_error': float(old_difference.max()), 'baseline_rmse': float(np.sqrt(np.mean(old_difference ** 2))),
    'previous_measurements': [
        {'label': 'production artifact with concurrent verification load', 'resources': baseline['candidate_resources'],
         'executable': baseline['candidate_test_provenance']['executable'], 'report_sha256': baseline['candidate_report_sha256']},
        {'label': 'test-release panic=unwind artifact after agent compilers stopped', 'resources': fixture_report['rust_process'],
         'executable': fixture_report['provenance']['executable'], 'report_sha256': file_sha256(fixture / 'report.json')},
    ],
    'timing_caveat': 'Cooperating tasks paused compilation/verification for production sample. Unrelated host activity is uncontrolled; earlier selected verifier calls took seconds. Baseline measured earlier in this session; repeated alternating long-context runs would be needed for a performance characterization.',
}
report_path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({key: report[key] for key in ('passed', 'candidate_resources', 'baseline_resources', 'candidate_over_baseline_elapsed_ratio', 'reference_max_abs_error', 'baseline_max_abs_error')}, indent=2), flush=True)
if not report['passed']:
    raise SystemExit('Production long-context comparison failed')
