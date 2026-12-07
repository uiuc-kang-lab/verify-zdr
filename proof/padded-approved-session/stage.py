"""Stage unchanged endpoint state machines, the versioned configuration and checked padded operations."""
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BOUNDARY=ROOT/'tee/boundary/src'
PROFILE=HERE.parent/'padded-profile-binding'
OPS=HERE.parent/'padded-channel-operations'
CODEC=HERE.parent/'padded-record'
RECEIPT=HERE.parent/'padded-delivery-receipt'
sys.path.insert(0,str(PROFILE))
# This helper is also named stage.py, so load the profile version by file.
import importlib.util
spec=importlib.util.spec_from_file_location('padded_configuration_stage',PROFILE/'stage.py')
profile=importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile)

def stage(work,client_extension=None,server_extension=None,extra_modules=()):
    src=work/'src'
    src.mkdir(parents=True)
    codec=work/'padded-record'
    codec.mkdir()
    shutil.copyfile(CODEC/'codec.rs',codec/'codec.rs')
    shutil.copyfile(OPS/'operations.rs',src/'operations.rs')
    shutil.copyfile(RECEIPT/'receipt.rs',src/'receipt.rs')
    (src/'preimage.rs').write_text(profile.stage_preimage((BOUNDARY/'preimage.rs').read_text()))
    for name,extension in [('client',client_extension),('server',server_extension)]:
        body=(BOUNDARY/(name+'.rs')).read_text()
        if extension is not None:
            body+='\n'+Path(extension).read_text()
        (src/(name+'.rs')).write_text(body)
    entries=[]
    for path in map(Path,extra_modules):
        if not path.stem.isidentifier() or (src/path.name).exists():
            raise ValueError(path)
        shutil.copyfile(path,src/path.name)
        entries.append('pub mod '+path.stem+';\n')
    lib=src/'lib.rs'
    lib.write_text('extern crate alloc;\npub use confined_boundary::{offer,policy,same_digest,handshake,composition,records};\n'
                   'pub mod preimage; pub mod client; pub mod server; pub mod operations; pub mod receipt;\n'+''.join(entries))
    return lib
