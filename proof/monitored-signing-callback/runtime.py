"""Compile and exercise the joined source using the parent's immutable public fixture."""
from pathlib import Path
import runpy
import tempfile

HERE=Path(__file__).resolve().parent
PARENT=HERE.parent/'online-signing-adapter'


def run(work,lib):
    orig=(PARENT/'archive.rs').read_text()
    first=orig.index('struct Keys;')
    end=orig.index('type PublicRequest=')
    head=orig[:first]+orig[end:orig.index('fn port(')]
    descriptor=orig[orig.index('fn descriptor('):orig.index('fn main()')]
    head=head.replace('online_signing_adapter::{Normalizer,Port,RawOracle}',
        'online_signing_adapter::RawOracle,incremental_signing_monitor::Slot,monitored_signing_callback::{canonical,CanonicalPort}')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        # Reuse the upstream offline build, lockfile checks, injected production
        # primitive methods and certificate/COSE query comparison without edits.
        source=Path(tmp)
        (source/'archive.rs').write_text(head+descriptor+(HERE/'archive.rs').read_text())
        parent=runpy.run_path(str(PARENT/'runtime.py'))['run']
        parent.__globals__['HERE']=source
        return parent(work,lib)
