from pathlib import Path
import runpy,shutil
HERE=Path(__file__).resolve().parent
PARENT=HERE.parent/'padded-designated-registration/stage.py'
def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT))['stage'](work,native)
    # The independent coin product is generic in the leaf score. Retain its original proof.
    src=lib.with_name('designation.rs');text=src.read_text()
    for fn in ('product','widen'):
        anchor='proof fn '+fn+'<'
        if text.count(anchor)!=1:raise ValueError(anchor)
        text=text.replace(anchor,'pub '+anchor)
    src.write_text(text)
    # Recheck a projection of the original affine token and of its native registration.
    with lib.with_name('entry.rs').open('a') as f:
        f.write('\nverus!{impl<P:Primitives> Bound<P>{pub fn address(&self)->(a:Address) ensures a==self.addr(), {self.addr}}}\n')
    with lib.with_name('registration.rs').open('a') as f:
        f.write((HERE/'registration.in').read_text())
    paths.append(HERE/'registration.in')
    for name in ('dynamic','comparison','capability'):
        p=HERE/(name+'.rs');shutil.copyfile(p,lib.with_name(p.name));paths.append(p)
        with lib.open('a') as f:f.write(f'pub mod {name};\n')
    return lib,[*paths,PARENT,HERE/'stage.py']
