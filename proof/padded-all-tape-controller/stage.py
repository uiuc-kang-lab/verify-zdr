from pathlib import Path
import runpy
import shutil
HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
BASE=PROOF/'padded-public-emission-policy/stage.py'
def stage(work,native):
    lib,paths=runpy.run_path(str(BASE))['stage'](work,native)
    added=[('decoding',PROOF/'padded-public-stopped-candidate/decoding.rs'),('handles',HERE/'resource.rs')]
    added.append(('all_tapes',HERE/'controller.rs'))
    with lib.open('a') as out:
        for module,path in added:
            shutil.copyfile(path,lib.with_name(module+'.rs'));out.write(f'pub mod {module};\n');paths.append(path)
    return lib,[*paths,BASE,HERE/'stage.py']
