from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
DISPATCH = PROOF / "padded-dynamic-dispatch-population/stage.py"
def stage(work, native):
    lib, paths = runpy.run_path(str(DISPATCH))["stage"](work, native)
    modules = [("lazy_bank", HERE / "lazy.rs")]
    with lib.open("a") as out:
        for name, source in modules:
            path = lib.with_name(name + ".rs")
            if path.exists():
                raise ValueError("duplicate staged module " + name)
            shutil.copyfile(source, path)
            out.write(f"pub mod {name};\n")
    return lib, [*paths, DISPATCH, HERE / "stage.py", *(p for _, p in modules)]
