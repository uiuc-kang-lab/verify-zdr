from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
DRIVER = PROOF / "padded-raw-return-driver/check.py"

def stage(work, native):
    lib, paths = runpy.run_path(str(DRIVER))["stage"](work, native)
    modules = {"exterior": PROOF/"padded-raw-exterior/exterior.rs", "raw_application": HERE/"join.rs"}
    with lib.open("a") as sink:
        for name, source in modules.items():
            dest = lib.with_name(name+".rs")
            if dest.exists():
                raise ValueError("duplicate staged module "+name)
            shutil.copyfile(source,dest)
            sink.write(f"pub mod {name};\n")
    return lib,[*paths,DRIVER,HERE/"stage.py",*modules.values()]
