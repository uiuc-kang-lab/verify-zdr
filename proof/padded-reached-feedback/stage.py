from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
BASE = PROOF/"padded-raw-byte-cuts/stage.py"
MONITOR = PROOF/"client-access-monitor/monitor.rs"


def stage(work,native):
    lib,paths=runpy.run_path(str(BASE))["stage"](work,native)
    body=MONITOR.read_text()
    begin=body.index("#[derive(Copy, Clone)]")
    declaration=body[begin:body.index("pub struct ObserverState",begin)]
    if declaration.count("pub enum Public")!=1:
        raise ValueError("monitor public-event API changed")
    lib.with_name("feedback_monitor.rs").write_text("use vstd::prelude::*;\nverus! {\n"+declaration+"}\n")
    with lib.open("a") as sink:
        sink.write("pub mod feedback_monitor;\npub mod feedback;\n")
    src=HERE/"feedback.rs";shutil.copyfile(src,lib.with_name("feedback.rs"))
    return lib,[*paths,BASE,HERE/"stage.py",MONITOR,src]
