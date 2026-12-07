"""Stage the common corrupt tester and original honest budget theorem."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
PRICES = HERE.parent / "padded-roster-advantage/prices.rs"


def stage(work):
    root = work / "mixed"
    root.mkdir()
    sources = [HERE / name for name in ("mixed.rs", "work.rs", "price.rs")] + [PRICES]
    lib = root / "lib.rs"
    for source in sources:
        shutil.copyfile(source, root / source.name)
    lib.write_text("".join(f"pub mod {source.stem};\n" for source in sources))
    return lib, [HERE / "stage.py", *sources]
