"""Install the two independently driven returned-receipt schedulers."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
INPUTS = (Path(__file__), HERE / "online_receipt_driver.rs")
BODIES = 2


def route(root):
    target = root.with_name("online_receipt_driver.rs")
    if target.exists() or "pub mod online_receipt_driver;" in root.read_text():
        raise ValueError("online receipt driver already attached")
    shutil.copyfile(HERE / target.name, target)
    with root.open("a") as out:
        out.write("\npub mod online_receipt_driver;\n")
