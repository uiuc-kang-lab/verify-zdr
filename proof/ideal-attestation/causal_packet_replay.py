"""Replay the finite fair-tape witness on the original scheduled packet dispatcher."""
import json
from pathlib import Path
import shutil

import check_packet_environment as packet

HERE = Path(__file__).resolve().parent
PARENT = HERE / 'packet_environment_evidence.json'
PARENT_SHA256 = 'c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670'
ORACLE = HERE / 'causal_packet_oracle.rs'
VECTORS = HERE / 'causal_packet_vectors.rs'


def run(work, verus, rustc, boundary_dir=None):
    """Optionally reuse confined_boundary exported by this invocation's clean gate."""
    work.mkdir(parents=True, exist_ok=True)
    packet.checked(PARENT, PARENT_SHA256)
    parent = json.loads(PARENT.read_bytes())
    for name, pin in parent['inputs_sha256'].items():
        packet.checked(packet.ROOT / name, pin)
    for name, pin in parent['tools_sha256'].items():
        packet.checked(verus.parent / name, pin)

    flags = [verus, '--crate-type', 'lib', '--num-threads', '4', '--triggers-mode', 'silent',
             '--out-dir', work]
    imports = []
    counts = {}

    def wire(name, fact, library):
        imports.extend(['--import', f'{name}={fact}', '--extern', f'{name}={library}'])

    def export(name, source):
        fact = work / f'{name}.vir'
        counts[name] = packet.strict([*flags, '--no-cheating', '--compile', '--export', fact,
                                      '--crate-name', name, *imports, source], work)
        wire(name, fact, work / f'lib{name}.rlib')

    if boundary_dir is None:
        export('confined_boundary', packet.BOUNDARY)
    else:
        wire('confined_boundary', boundary_dir / 'boundary.vir', boundary_dir / 'libconfined_boundary.rlib')
        flags.extend(['-L', f'dependency={boundary_dir}'])
    export('joint_game', HERE / 'joint_game.rs')
    driver = work / 'query_driver.rs'
    packet.stage_driver(driver)
    packet.checked(driver, parent['staged_driver_sha256'])
    export('query_driver', driver)
    for path in (packet.ARGUMENTS, packet.WITNESS, ORACLE):
        shutil.copyfile(path, work / path.name)
    main = work / packet.MAIN.name
    main.write_text(packet.MAIN.read_text() + '\npub mod causal_packet_oracle;\n')
    counts['packet_environment_with_toy_port'] = packet.strict(
        [*flags, '--no-cheating', '--compile', '--crate-name', 'packet_environment', *imports,
         '-L', f'dependency={work}', main], work)
    for name in ('query_driver', 'joint_game', 'confined_boundary'):
        if name in counts and counts[name] != parent['strict_verified'][name]:
            raise ValueError('different predecessor verification count for ' + name)

    binary = work / 'causal_packet_vectors'
    search = ['-L', f'dependency={work}', '-L', f'dependency={verus.parent}']
    if boundary_dir is not None:
        search += ['-L', f'dependency={boundary_dir}']
    packet.capture([rustc, '--edition=2021', *search, '--extern', f'query_driver={work}/libquery_driver.rlib',
                    '--extern', f'packet_environment={work}/libpacket_environment.rlib', VECTORS, '-o', binary], work)
    result = json.loads(packet.capture([binary], work)[1])
    return {'strict_verified': counts, 'finite_packet_experiment': result,
            'packet_environment_receipt_sha256': PARENT_SHA256}
