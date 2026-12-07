from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
EMISSION = PROOF / 'padded-public-emission-policy/stage.py'
FAILURE = PROOF / 'padded-public-exhaustion'


def stage(work, native):
    lib, paths = runpy.run_path(str(EMISSION))['stage'](work, native)
    modules = [FAILURE / 'public_failure.rs', FAILURE / 'public_charge.rs', HERE / 'decoding.rs', HERE / 'candidate.rs']
    with lib.open('a') as out:
        for path in modules:
            shutil.copyfile(path, lib.with_name(path.name))
            out.write(f'pub mod {path.stem};\n')
    return lib, [*paths, *modules, EMISSION, HERE / 'stage.py']
