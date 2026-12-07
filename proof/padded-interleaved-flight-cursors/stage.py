"""Join the original source flight constructors and roster in one nominal crate."""
from pathlib import Path
import runpy
import shutil

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
ROSTER=PROOF/'padded-interleaved-roster/check.py'
FLIGHTS=PROOF/'padded-simulator-flights'
OFFER=PROOF/'padded-simulator-offer/check.py'

def stage(work):
    modules=runpy.run_path(str(ROSTER))['stage'](work)
    runpy.run_path(str(OFFER))['stage_provider'](work)
    for name in ('client','nitro_client'):
        shutil.copyfile(ROOT/'tee/boundary/src'/f'{name}.rs',work/f'{name}.rs')
    for name,ext in [('client',PROOF/'issued-responder-flight/accepted.rs'),('server',FLIGHTS/'valid.rs')]:
        with (work/f'{name}.rs').open('a') as out:
            out.write(ext.read_text())
    for path in (FLIGHTS/'flights.rs',FLIGHTS/'operands.rs',HERE/'cursors.rs',HERE/'source.rs',HERE/'interleave.rs'):
        shutil.copyfile(path,work/path.name)
    names=[m.stem for m in modules]+['provider','preimage','server','client','nitro_client','flights','operands','cursors','source','interleave']
    lib=work/'lib.rs'
    lib.write_text('extern crate alloc; pub use confined_boundary::{attestation_acceptance,offer,policy,same_digest,handshake,composition,records};\n'
                   +''.join(f'pub mod {name};\n' for name in names))
    return lib
