"""Feed the archived-mapping event adapter into the compiled Verus client controller."""
from itertools import combinations
import json
import lzma
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

import check as native
from event_source import COMPLETE, PROMPT, EventSource, LocalCompletion, PromptNotice, load_bias

HERE = Path(__file__).resolve().parent
HISTORY = HERE.parent / "padded-client-event-history"


def compile_controller(work):
    checker = runpy.run_path(str(HISTORY / "check.py"))
    receipt = checker["check"](work)
    toolkit = Path(os.environ.get("ZDR_VERUS_TOOLS", Path(os.environ["ZDR_VERUS"]).resolve().parent))
    executable = work / "controller"
    subprocess.run(["rustc", "--edition=2021", "-L", f"dependency={toolkit}",
                    "--extern", f"history={work / 'liblib.rlib'}", HERE / "controller.rs",
                    "-o", executable], check=True)
    return executable, receipt


class Trace:
    def __init__(self, binary, launches):
        self.launches = launches
        self.sources = [EventSource(binary, launch) for launch in launches]
        self.bias = [load_bias(binary, launch.mapping) for launch in launches]
        self.actions = []
        self.outputs = []

    def row(self, kind, session, bit=False, *, request="-", completion=False, delivery=False):
        self.actions.append(f"{kind} {session} {int(bit)}")
        self.outputs.append(f"{request} {int(completion)} {int(delivery)}")

    def stop(self, session, pc):
        source = self.sources[session]
        projected = source.observe(native.stop_for(self.launches[session], pc + self.bias[session]))
        if isinstance(projected, PromptNotice):
            self.row("prompt", projected.address, projected.accepted)
            self.row("select", session, request=f"{session}:{int(projected.accepted)}")
        elif isinstance(projected, LocalCompletion):
            self.row("receipt", projected.address, True, completion=True)
        else:
            raise ValueError("unknown projected event")

    def run(self, executable):
        observed = subprocess.check_output([executable], input="\n".join(self.actions), text=True)
        if observed.splitlines() != self.outputs:
            raise ValueError(f"unexpected controller effects: {observed.splitlines()}")


def main(work):
    replay = native.main()
    if replay != json.loads((HERE / "evidence.json").read_bytes()):
        raise ValueError("native event replay differs from its recorded evidence")
    archive = native.NATIVE
    binary = lzma.decompress((archive / "nitro-client-x86.xz").read_bytes())
    dispatch = json.loads((archive / "native-write-dispatch-evidence.json").read_bytes())
    launches = [native.archived_launch(run, index, []) for index, run in enumerate(dispatch["runs"])]
    executable, controller = compile_controller(work)
    accepted, = [pc for pc, bit in PROMPT.items() if bit]

    # The native replay provides a signed launch's actual mappings and a
    # generated trap. Decode status comes from a separate trusted callback;
    # the marker contains no information about it.
    prefixes = 0
    for first_positions in combinations(range(4), 2):
        for length in range(5):
            trace = Trace(binary, launches)
            reached = [0, 0]
            for position in range(length):
                session = 0 if position in first_positions else 1
                if reached[session] == 0:
                    trace.stop(session, accepted)
                    trace.row("decoded", session, session == 0)
                else:
                    if session == 1:
                        trace.row("service", session, True)
                    trace.stop(session, COMPLETE)
                    if session == 0:
                        trace.row("service", session, False)
                    trace.row("output", session, False)
                    trace.row("output", session, True, delivery=session == 0)
                    trace.row("output", session, True)
                reached[session] += 1
            trace.run(executable)
            prefixes += 1

    refused = 0
    for session in range(len(launches)):
        for pc, bit in PROMPT.items():
            if bit:
                continue
            trace = Trace(binary, launches)
            trace.row("decoded", session, True)
            trace.row("receipt", session, True)
            trace.stop(session, pc)
            trace.row("decoded", session, True)
            trace.row("receipt", session, True)
            trace.row("output", session, True)
            trace.run(executable)
            refused += 1

    paths = (Path(__file__).resolve(), HERE / "controller.rs", HERE / "evidence.json")
    pins = {**replay["inputs_sha256"], **controller["inputs_sha256"],
            **{str(path.relative_to(native.ROOT)): native.sha(path.read_bytes()) for path in paths}}
    if any(native.sha((native.ROOT / name).read_bytes()) != digest for name, digest in pins.items()):
        raise ValueError("changed replay input")
    return {"stopped_interleavings": prefixes, "refusal_histories": refused,
            "verified_controller_obligations": controller["verified"],
            "live_breakpoint_execution": False, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="native-v2-controller-") as directory:
        print(json.dumps(main(Path(directory)), indent=2, sort_keys=True))
