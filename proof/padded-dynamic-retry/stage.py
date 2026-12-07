from pathlib import Path
import runpy,shutil,tempfile
HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
PUBLIC=PROOF/'padded-public-stopped-candidate/stage.py'
DYNAMIC=PROOF/'padded-dynamic-registration/stage.py'
def stage(work,native):
    lib,paths=runpy.run_path(str(PUBLIC))['stage'](work,native)
    # Both parents build on the same interleaved application. Add only its dynamic extension.
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        other,inputs=runpy.run_path(str(DYNAMIC))['stage'](Path(tmp),native)
        paths.extend(inputs)
        extra=('designation','owned_noise','owned_operations','peer','registration','entry','dynamic','comparison','capability')
        with lib.open('a') as out:
            for mod in extra:
                path=lib.with_name(mod+'.rs')
                if path.exists():raise ValueError('duplicate module '+mod)
                shutil.copyfile(other.with_name(path.name),path)
                out.write(f'pub mod {mod};\n')
    with lib.open('a') as out:
        shutil.copyfile(HERE/'complete.rs',lib.with_name('complete.rs'))
        out.write('pub mod complete;\n')
    return lib,[*paths,PUBLIC,DYNAMIC,HERE/'complete.rs',HERE/'stage.py']
