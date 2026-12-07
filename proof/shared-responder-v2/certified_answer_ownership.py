"""Challenge the compiled invariant lifetimes and single-use certified receipt."""
import json
from pathlib import Path
import subprocess
import tempfile

SAME_RUN = """
fn keep_peer<'r,K:nk::Primitives>(x:owned::SourcePeer<'r,K>)->owned::SourcePeer<'r,K>{x}
fn keep_grant<'r>(x:owned::CertifiedGrant<'r>)->owned::CertifiedGrant<'r>{x}
fn keep_writer<'r>(x:CertifiedOutput<'r,external_continuation::ExternalWriter>)->CertifiedOutput<'r,external_continuation::ExternalWriter>{x}
"""
OWNERSHIP = (
    ('same_run_certified_parts','owned_application',SAME_RUN,None),
    ('rebind_registered_source_peer','owned_application',
     "fn change_peer<'a:'b,'b,K:nk::Primitives>(x:owned::SourcePeer<'a,K>)->owned::SourcePeer<'b,K>{x}", 'lifetime may not live long enough'),
    ('rebind_certified_packet_grant','owned_application',
     "fn change_grant<'a:'b,'b>(x:owned::CertifiedGrant<'a>)->owned::CertifiedGrant<'b>{x}", 'lifetime may not live long enough'),
    ('rebind_certified_writer','committed_application',
     "fn change_writer<'a:'b,'b>(x:CertifiedOutput<'a,external_continuation::ExternalWriter>)->CertifiedOutput<'b,external_continuation::ExternalWriter>{x}", 'lifetime may not live long enough'),
    ('reuse_certified_receipt','committed_application',
     "fn replay<'r,D:external_continuation::application_lane::Digest>(x:CertifiedOutput<'r,external_continuation::ExternalReceipt>)->(bool,bool){(x.accept::<D>(),x.accept::<D>())}", 'use of moved value'),
)

def ownership_controls(work, entries, rustc, libraries):
    exports = work / 'exports'
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        source = directory / 'certified_ownership_probe.rs'
        for label, crate, probe, expected in OWNERSHIP:
            deps = entries[crate][1]
            if not {'external_continuation', 'confined_boundary'}.issubset(deps):
                raise ValueError('different certified application imports')
            source.write_text(
                f'extern crate {crate} as application;\n'
                'use confined_boundary::{effects::measured_prelude::owned, noise_nk as nk};\n'
                'use external_continuation::CertifiedOutput;\n' + probe + '\n'
            )
            args = [rustc, '--edition=2021', '--crate-type=lib', '-A', 'warnings',
                    '-L', f'dependency={libraries}', '-L', f'dependency={exports}']
            for dep in (crate, 'confined_boundary', 'external_continuation'):
                args.extend(['--extern', f'{dep}={exports}/lib{dep}.rlib'])
            result = subprocess.run([*args, '--emit=metadata', '--error-format=json', source],
                                    cwd=directory, capture_output=True, text=True, timeout=180)
            if expected is None:
                if result.returncode:
                    raise ValueError(f'ordinary same-run handles failed for {label}\n{result.stderr}')
                continue
            errors = [msg for line in result.stderr.splitlines()
                      if (msg := json.loads(line)).get('level') == 'error' and msg.get('spans')]
            if not result.returncode or not errors or any(expected not in msg['message'] or not any(
                    span['is_primary'] and Path(span['file_name']).name == source.name for span in msg['spans']
                    ) for msg in errors):
                raise ValueError(f'unexpected compiler result for {label}\n{result.stderr}')
    return sorted(label for label, _, _, expected in OWNERSHIP if expected)
