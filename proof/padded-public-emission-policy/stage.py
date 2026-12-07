from pathlib import Path
import runpy
import shutil

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
BASE=PROOF/'padded-online-ideal-publication/check.py'
def stage(work,native):
    lib,paths=runpy.run_path(str(BASE))['stage'](work,native)
    setup=lib.with_name('setup.rs')
    src=setup.read_text()
    for name in ('conditional','gather'):
        anchor='\nproof fn '+name+'<'
        if src.count(anchor)!=1:
            raise ValueError('changed setup helper '+name)
        src=src.replace(anchor,'\npub proof fn '+name+'<')
    setup.write_text(src)
    with lib.open('a') as out:
        for name,path in [('poll',PROOF/'padded-cancellation-observer/poll.rs'),('emission',HERE/'policy.rs'),('public_law',HERE/'law.rs'),('public_native',HERE/'native.rs')]:
            shutil.copyfile(path,lib.with_name(name+'.rs'))
            out.write(f'pub mod {name};\n')
            paths.append(path)
    with lib.with_name('poll.rs').open('a') as out:
        out.write("verus! {impl Notice{pub fn disclosed(&self)->(x:(u64,u64,Code)) ensures x==self.fields(), {(self.who,self.serial,self.code)}}}\n")
    return lib,[*paths,BASE,HERE/'stage.py']
