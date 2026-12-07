"""Complete the human-readable catalog from unambiguous, shared profile selections."""
from collections import defaultdict
import re

from exercise_reference_releases import proof_fields, require


def ordinary_field(selected, pointer):
    """Translate a JSON pointer through ordinary object keys to the catalog's dotted path."""
    parts = pointer.split('/')[1:-1]  # proof_fields supplies the final proof_sha256.
    if not parts:
        return None
    current = selected
    for key in parts:
        if not key or '.' in key or '~' in key or not isinstance(current, dict):
            return None
        current = current[key]
    return '.'.join(parts)


def profile_entries(selected):
    receipts = defaultdict(list)
    for path, digest in selected['evidence_sha256'].items():
        match = re.fullmatch(r'proof/([^/]+)/evidence\.json', path)
        if match and match[1] not in ('.', '..') and isinstance(digest, str):
            receipts[digest].append(path)

    fields = defaultdict(list)
    for pointer, digest in proof_fields(selected):
        if isinstance(digest, str) and re.fullmatch(r'[0-9a-f]{64}', digest):
            field = ordinary_field(selected, pointer)
            if field is not None:
                fields[digest].append(field)

    return {(paths[0], digest, fields[digest][0]) for digest, paths in receipts.items()
            if len(paths) == 1 and len(fields[digest]) == 1}


def missing_shared_entries(existing, selected_profiles):
    require(isinstance(existing, dict), 'v5 archive lacks its proof catalog')
    require(set(selected_profiles) == {'original', 'framed'}, 'shared catalog requires both release profiles')
    required = profile_entries(selected_profiles['original']) & profile_entries(selected_profiles['framed'])
    # Earlier catalog entries can contain different proof shapes. Preserve them
    # and let the existing per-profile signed-map checks validate those entries.
    present = set()
    for entry in existing.values():
        if isinstance(entry, dict):
            triple = tuple(entry.get(k) for k in ('receipt', 'sha256', 'selected_field'))
            if all(isinstance(value, str) for value in triple):
                present.add(triple)
    return sorted(required - present)


def complete_shared_catalog(existing, selected_profiles):
    """Return an idempotent catalog, retaining all existing labels and their entries."""
    result = dict(existing)
    for path, digest, field in missing_shared_entries(existing, selected_profiles):
        base = path.split('/')[1].replace('-', '_')
        label = base
        suffix = 2
        while label in result:
            label = f'{base}_{suffix}'
            suffix += 1
        result[label] = {'receipt': path, 'sha256': digest, 'selected_field': field}
    return dict(sorted(result.items()))


def validate(existing, selected_profiles):
    missing = missing_shared_entries(existing, selected_profiles)
    if missing:
        path, _, field = missing[0]
        raise ValueError(f'v5 proof catalog omits {path} at {field} ({len(missing)} missing)')
