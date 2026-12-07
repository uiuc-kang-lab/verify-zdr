#!/usr/bin/env python3
"""Validate the reviewed TCB inventory and bind it to present source bytes.

This is an inventory consistency check, not a call-graph analysis, formal
assumption-completeness proof, dependency audit or deployed-artifact certificate.
The negative fixtures operate on in-memory copies and never alter source files.
"""
import argparse
from collections import Counter
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SOURCE_ROOTS = ('src', 'proof/stdlib/src', 'tee/src', 'tee/boundary/src',
                'tee/nitro/src', 'tee/producer/src')
CATEGORIES = {'checked-contracts', 'mixed-checked-and-trusted',
              'trusted-specification', 'trusted-native-adapter', 'public-data',
              'module-glue', 'compatibility-only', 'untrusted-host'}
DISPOSITIONS = {'prove', 'narrow', 'retain'}
TARGETS = {'aarch64-unknown-linux-musl', 'x86_64-unknown-linux-musl'}
FEATURES = {'service', 'client'}
PROFILE_KEYS = {(feature, target) for feature in FEATURES for target in TARGETS} | {
    ('machine-assurance', 'aarch64-unknown-linux-musl')}
DEPENDENCY_INPUTS = ('Cargo.toml', 'Cargo.lock', 'tee/Cargo.toml', 'tee/Cargo.lock',
                     'tee/nitro/Cargo.toml', 'tee/boundary/Cargo.toml', 'tee/producer/Cargo.toml',
                     'tee/vendor/snow/Cargo.toml', 'tee/vendor/aws-nitro-enclaves-nsm-api/Cargo.toml')
TRUST_MARKERS = {
    'assume-specification': r'\bassume_specification\b',
    'external-body': r'\bverifier\s*::\s*external_body\b',
    'external-type-specification': r'\bverifier\s*::\s*external_type_specification\b',
    'external-fn-specification': r'\bverifier\s*::\s*external_fn_specification\b',
    'external': r'\bverifier\s*::\s*external\b',
    'trusted-module': r'\bverus\s*::\s*trusted\b',
    'assume': r'\bassume\s*(?:!\s*)?\(',
    'admit': r'\badmit\s*(?:!\s*)?\(',
}


class Invalid(Exception):
    def __init__(self, code, message):
        self.code = code
        super().__init__(f'{code}: {message}')


def require(condition, code, message):
    if not condition:
        raise Invalid(code, message)


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def relative_path(value):
    require(nonempty(value) and '\\' not in value, 'invalid-path', repr(value))
    path = PurePosixPath(value)
    require(not path.is_absolute() and '..' not in path.parts
            and str(path) == value and value != '.', 'invalid-path', value)
    return ROOT / value


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_source(path):
    file = relative_path(path)
    require(file.is_file() and not file.is_symlink(), 'missing-source', path)
    require(file.resolve().is_relative_to(ROOT), 'invalid-path', path)
    data = file.read_bytes()
    try:
        text = data.decode('utf-8')
    except UnicodeDecodeError as error:
        raise Invalid('source-encoding', path) from error
    return data, text


def discover():
    result = set()
    for directory in SOURCE_ROOTS:
        path = ROOT / directory
        require(path.is_dir(), 'missing-root', directory)
        result.update(file.relative_to(ROOT).as_posix() for file in path.rglob('*.rs'))
    return result


def by_id(items, label, prefix):
    require(isinstance(items, list) and items, 'invalid-schema', label)
    result = {}
    for item in items:
        require(isinstance(item, dict), 'invalid-schema', label)
        identity = item.get('id')
        require(nonempty(identity) and re.fullmatch(prefix + r'[A-Z0-9-]+', identity),
                'invalid-id', f'{label}: {identity}')
        require(identity not in result, 'duplicate-id', identity)
        result[identity] = item
    return result


def references(refs, known, owner, code):
    require(isinstance(refs, list) and refs, 'invalid-schema', f'{owner} references')
    require(all(nonempty(ref) for ref in refs) and len(refs) == len(set(refs)),
            'invalid-schema', f'{owner} references')
    for ref in refs:
        require(ref in known, code, f'{owner} -> {ref}')


def marker_counts(content):
    """Conservative textual guard, deliberately not a Rust semantic parser.

    Ignore only whole-line // comments, including /// and //! documentation.
    Inline/block comments and string contents remain scanned and may require
    reviewed false-positive entries. Ordinary Gate::admit names are explicitly
    classified as name collisions. This guard is not a complete TCB analysis.
    """
    result = Counter()
    for path, (_, text) in content.items():
        lines = text.splitlines(keepends=True)
        scanned = ''.join('\n' if line.lstrip().startswith('//') else line for line in lines)
        scanned_lines = scanned.splitlines()
        for kind, pattern in TRUST_MARKERS.items():
            for match in re.finditer(pattern, scanned):
                index = scanned.count('\n', 0, match.start())
                result[(path, kind, scanned_lines[index].strip())] += 1
    return result


def validate(inventory, observed_sources=None, source_text_overrides=None):
    require(isinstance(inventory, dict) and inventory.get('schema_version') == 1,
            'invalid-schema', 'schema_version must be 1')
    require(inventory.get('source_roots') == list(SOURCE_ROOTS),
            'invalid-root-set', 'fixed first-party source roots must all remain inventoried')
    require(nonempty(inventory.get('description')), 'invalid-schema', 'description')
    require(isinstance(inventory.get('limitations'), list)
            and all(nonempty(item) for item in inventory['limitations'])
            and inventory['limitations'], 'invalid-schema', 'limitations')

    premises = by_id(inventory.get('premises'), 'premises', 'P-')
    exclusions = by_id(inventory.get('exclusions'), 'exclusions', 'X-')
    components = by_id(inventory.get('components'), 'components', '(?:C-|A-|U-|M-)')
    for identity, premise in premises.items():
        require(premise.get('disposition') in DISPOSITIONS and nonempty(premise.get('statement')),
                'invalid-premise', identity)
    for identity, exclusion in exclusions.items():
        require(nonempty(exclusion.get('statement')), 'invalid-exclusion', identity)
    references(inventory.get('global_premises'), premises, 'global_premises', 'missing-premise')

    sources = inventory.get('sources')
    require(isinstance(sources, list) and sources, 'invalid-schema', 'sources')
    source_map = {}
    used_components = set()
    for source in sources:
        require(isinstance(source, dict), 'invalid-schema', 'source entry')
        path = source.get('path')
        relative_path(path)
        require(path.endswith('.rs') and any(path.startswith(root + '/') for root in SOURCE_ROOTS),
                'invalid-source-root', path)
        require(path not in source_map, 'duplicate-source', path)
        require(source.get('category') in CATEGORIES and nonempty(source.get('coverage')),
                'invalid-coverage', path)
        references(source.get('components'), components, path, 'missing-component')
        used_components.update(source['components'])
        source_map[path] = source
    observed = discover() if observed_sources is None else set(observed_sources)
    require(not (observed - source_map.keys()), 'unclassified-source',
            ', '.join(sorted(observed - source_map.keys())))
    require(not (source_map.keys() - observed), 'missing-source',
            ', '.join(sorted(source_map.keys() - observed)))
    require(used_components == set(components), 'unused-component',
            ', '.join(sorted(set(components) - used_components)))

    content = {path: read_source(path) for path in sorted(source_map)}
    for path, text in (source_text_overrides or {}).items():
        require(path in content and isinstance(text, str), 'invalid-source-override', path)
        content[path] = (text.encode(), text)
    markers = inventory.get('trust_markers')
    require(isinstance(markers, list) and markers, 'invalid-schema', 'trust_markers')
    require(nonempty(inventory.get('trust_marker_scan_scope')), 'invalid-schema', 'trust_marker_scan_scope')
    expected_markers = Counter()
    for marker in markers:
        require(isinstance(marker, dict), 'invalid-schema', 'trust marker')
        path, kind, anchor = marker.get('path'), marker.get('kind'), marker.get('anchor')
        require(path in content and kind in TRUST_MARKERS and nonempty(anchor), 'invalid-trust-marker', repr(marker))
        require(isinstance(marker.get('count'), int) and not isinstance(marker['count'], bool)
                and marker['count'] > 0, 'invalid-trust-marker', repr(marker))
        key = (path, kind, anchor)
        require(key not in expected_markers, 'duplicate-trust-marker', repr(key))
        require(marker.get('classification') in {'trusted-premise', 'name-collision'}
                and nonempty(marker.get('reason')), 'invalid-trust-marker', repr(key))
        if marker['classification'] == 'trusted-premise':
            references(marker.get('premises'), premises, str(key), 'missing-premise')
        else:
            require(marker.get('premises') == [], 'invalid-trust-marker', 'name collision must have no premise claim')
        expected_markers[key] = marker['count']
    actual_markers = marker_counts(content)
    require(actual_markers == expected_markers, 'trust-marker-drift',
            'added/unrecorded=' + repr(list((actual_markers - expected_markers).items()))
            + '; removed/changed=' + repr(list((expected_markers - actual_markers).items())))
    used_premises = set(inventory['global_premises'])
    anchors = []
    for identity, component in components.items():
        require(nonempty(component.get('scope')) and nonempty(component.get('coverage')),
                'invalid-coverage', identity)
        references(component.get('premises'), premises, identity, 'missing-premise')
        used_premises.update(component['premises'])
        entries = component.get('anchors')
        require(isinstance(entries, list) and entries, 'invalid-schema', identity + ' anchors')
        for anchor in entries:
            require(isinstance(anchor, dict), 'invalid-schema', identity + ' anchor')
            path, text = anchor.get('path'), anchor.get('text')
            require(path in source_map and nonempty(text), 'invalid-anchor', identity)
            require(identity in source_map[path]['components'], 'anchor-component-mismatch',
                    f'{identity} not assigned to {path}')
            source_text = content[path][1]
            require(text in source_text, 'missing-anchor', f'{identity} {path}: {text}')
            positions = [match.start() for match in re.finditer(re.escape(text), source_text)]
            anchors.append({'component': identity, 'path': path, 'text': text,
                            'lines': [source_text.count('\n', 0, position) + 1 for position in positions]})
    require(used_premises == set(premises), 'unused-premise',
            ', '.join(sorted(set(premises) - used_premises)))

    profiles = inventory.get('dependency_profiles')
    require(isinstance(profiles, list) and len(profiles) == len(PROFILE_KEYS),
            'invalid-dependency-profiles', 'all deployment and machine-assurance profiles required')
    observed_profiles = set()
    profile_ids = set()
    for profile in profiles:
        require(isinstance(profile, dict), 'invalid-dependency-profile', 'object required')
        key = (profile.get('features'), profile.get('target'))
        require(key in PROFILE_KEYS,
                'invalid-dependency-profile', repr(key))
        require(key not in observed_profiles, 'duplicate-dependency-profile', repr(key))
        observed_profiles.add(key)
        require(nonempty(profile.get('id')) and profile['id'] not in profile_ids,
                'invalid-dependency-profile', 'unique id')
        profile_ids.add(profile['id'])
        require(profile.get('manifest') == 'tee/Cargo.toml'
                and profile.get('package') == 'confined-nitro'
                and profile.get('edges') == 'normal,build'
                and nonempty(profile.get('rustup_toolchain')) and nonempty(profile.get('claim')),
                'invalid-dependency-profile', profile['id'])
    return {'valid': True, 'counts': {'sources': len(source_map), 'components': len(components),
                                     'premises': len(premises), 'exclusions': len(exclusions),
                                     'anchors': len(anchors), 'dependency_profiles': len(profiles),
                                     'trust_markers': sum(actual_markers.values())},
            'source_sha256': {path: sha256(data) for path, (data, _) in content.items()},
            'categories': {category: sum(source['category'] == category for source in sources)
                           for category in sorted(CATEGORIES)},
            'premise_dispositions': {value: sum(premise['disposition'] == value for premise in premises.values())
                                     for value in sorted(DISPOSITIONS)},
            'anchors': anchors, 'trust_markers': markers,
            'trust_marker_scan_scope': inventory['trust_marker_scan_scope'],
            'limitations': inventory['limitations']}


def negative_fixtures(inventory):
    """Reject semantic inventory defects without touching repository contents."""
    fixtures = []
    missing = copy.deepcopy(inventory)
    missing['premises'] = [premise for premise in missing['premises'] if premise['id'] != 'P-STREAM']
    fixtures.append(('missing-referenced-premise', missing, None, None, 'missing-premise'))
    fixtures.append(('new-unclassified-source', copy.deepcopy(inventory),
                     discover() | {'tee/nitro/src/unclassified_fixture.rs'}, None, 'unclassified-source'))
    fixtures.append(('missing-expected-source', copy.deepcopy(inventory),
                     discover() - {'tee/nitro/src/protocol.rs'}, None, 'missing-source'))
    anchor = copy.deepcopy(inventory)
    anchor['components'][0]['anchors'][0]['text'] = 'UNREACHABLE_TCB_NEGATIVE_FIXTURE_ANCHOR_981762'
    fixtures.append(('missing-source-anchor', anchor, None, None, 'missing-anchor'))
    roots = copy.deepcopy(inventory)
    roots['source_roots'].remove('tee/nitro/src')
    fixtures.append(('dropped-source-root', roots, None, None, 'invalid-root-set'))
    markers = copy.deepcopy(inventory)
    markers['trust_markers'].pop()
    fixtures.append(('missing-trust-marker-entry', markers, None, None, 'trust-marker-drift'))
    path = 'tee/boundary/src/stream.rs'
    text = (ROOT / path).read_text() + '\nverus! { proof fn inventory_negative_fixture() { assume(false); } }\n'
    fixtures.append(('new-assumption-in-existing-source', copy.deepcopy(inventory), None,
                     {path: text}, 'trust-marker-drift'))
    outcomes = []
    for name, mutated, sources, overrides, expected in fixtures:
        try:
            validate(mutated, sources, overrides)
        except Invalid as error:
            require(error.code == expected, 'self-test-failure',
                    f'{name}: expected {expected}, got {error.code}')
            outcomes.append({'name': name, 'rejected_as': error.code})
        else:
            raise Invalid('self-test-failure', f'{name} was accepted')
    return outcomes


def dependency_graphs(profiles):
    cargo = ROOT / '.tools/cargo/bin/cargo'
    require(cargo.is_file(), 'missing-tool', str(cargo))
    results = []
    for profile in profiles:
        command = [str(cargo), 'tree', '--manifest-path', profile['manifest'],
                   '-p', profile['package'], '--no-default-features', '--features', profile['features'],
                   '--locked', '--offline', '--target', profile['target'], '-e', profile['edges'],
                   '-f', '{p} [{f}]']
        env = dict(os.environ, CARGO_HOME=str(ROOT / '.tools/cargo'),
                   RUSTUP_HOME=str(ROOT / '.tools/rustup'), RUSTUP_TOOLCHAIN=profile['rustup_toolchain'])
        try:
            result = subprocess.run(command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as error:
            raise Invalid('dependency-graph-failure', f'{profile["id"]}: {error}') from error
        require(result.returncode == 0, 'dependency-graph-failure',
                f'{profile["id"]}: {result.stderr.strip()}')
        results.append({'id': profile['id'], 'command': command, 'cwd': str(ROOT),
                        'rustup_toolchain': profile['rustup_toolchain'], 'returncode': result.returncode,
                        'stdout': result.stdout, 'stdout_sha256': sha256(result.stdout.encode()),
                        'stderr': result.stderr, 'stderr_sha256': sha256(result.stderr.encode()),
                        'claim': profile['claim']})
    return results


def dependency_input_hashes():
    result = {}
    for path in DEPENDENCY_INPUTS:
        file = ROOT / path
        require(file.is_file(), 'missing-dependency-input', path)
        result[path] = sha256(file.read_bytes())
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', help='also run seven in-memory negative fixtures')
    parser.add_argument('--inventory', type=Path, default=ROOT / 'assurance/tcb.json')
    parser.add_argument('--output', type=Path, default=ROOT / 'target/assurance/report.json')
    args = parser.parse_args()
    # Never leave an earlier valid report if validation or dependency capture fails.
    args.output.unlink(missing_ok=True)
    try:
        data = args.inventory.read_bytes()
        inventory = json.loads(data)
        report = validate(inventory)
        report['negative_fixtures'] = negative_fixtures(inventory) if args.self_test else []
        report['dependency_input_sha256'] = dependency_input_hashes()
        report['dependency_graphs'] = dependency_graphs(inventory['dependency_profiles'])
        # Catch source edits during dependency capture rather than binding mixed states.
        after = validate(inventory)
        require(after['source_sha256'] == report['source_sha256'], 'source-changed',
                'first-party source changed while inventory report was being generated')
        require(args.inventory.read_bytes() == data, 'inventory-changed', 'inventory changed during validation')
        require(dependency_input_hashes() == report['dependency_input_sha256'], 'dependency-input-changed',
                'Cargo manifests or lockfiles changed during dependency capture')
        report['inventory_sha256'] = sha256(data)
        report['validator_sha256'] = sha256(Path(__file__).read_bytes())
        report['schema_version'] = 1
        report['claim'] = 'Structural source/trust inventory consistency and selected Cargo graphs; not proof completeness or deployed-artifact qualification.'
        args.output.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.output.with_suffix(args.output.suffix + '.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(args.output)
        counts = report['counts']
        print(f'Inventory valid: {counts["sources"]} source files, {counts["components"]} components, '
              f'{counts["premises"]} premises, {counts["anchors"]} anchors, '
              f'{counts["trust_markers"]} reviewed trust markers, '
              f'{counts["dependency_profiles"]} dependency profiles; '
              f'{len(report["negative_fixtures"])} negative fixtures rejected.')
        print(f'Report: {args.output}')
    except (Invalid, OSError, ValueError) as error:
        print(f'Inventory validation failed: {error}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
