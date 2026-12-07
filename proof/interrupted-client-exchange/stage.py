"""Stage the original monitored client and interrupted service in one crate."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parent / "owned-noise-exchange"
SERVICE = HERE.parent / "interrupted-service-response"
MODULES = {"frames.rs": "interrupted_client_frames", "exchange.rs": "interrupted_client_exchange"}


def extend(lib):
    """Add this proof to a stage already containing both parent articles."""
    if not all(lib.with_name(name + ".rs").exists() for name in
               ("owned_noise_exchange", "interrupted_service_response")):
        raise ValueError("stage the monitored Noise client and interrupted service first")
    channel = lib.with_name("noise_nk.rs")
    if "interrupted_flight_lengths" in channel.read_text():
        raise ValueError("duplicate channel lemma")
    with channel.open("a") as writer:
        writer.write("\n" + (HERE / "flight.rs").read_text())
    for filename, module in MODULES.items():
        target = lib.with_name(module + ".rs")
        if target.exists():
            raise ValueError("duplicate module " + module)
        shutil.copyfile(HERE / filename, target)
        with lib.open("a") as writer:
            writer.write("\n#[cfg(verus_keep_ghost)] pub mod " + module + ";\n")
    return lib


def stage(work):
    lib = runpy.run_path(str(CLIENT / "check.py"))["stage"](work)
    runpy.run_path(str(SERVICE / "stage.py"))["extend"](lib)
    return extend(lib)
