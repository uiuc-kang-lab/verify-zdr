"""Place an enrolled mailbox relay and its private worker before either handles requests."""
import argparse
from contextlib import ExitStack, contextmanager
import fcntl
import json
import os
from pathlib import Path
import resource
import select
import stat
import subprocess
import sys
import time

from addressed_reference import WEIGHTS, digest
from standby_worker import locked_bytes, partition, topology_for_cpu, WORKSPACE_BYTES


WORKER_CPU = "V3_MAILBOX_WORKER_CPU"
STACK_BYTES = 512 * 1024
WORKER = "d043dad09967b47d67e27208e7c25cd2f775610040c0790bc0c81765c4e0ca0e"
FIXED_STACK_WORKER = "857b65bf22eb8ab36ec2651ab68bde03272fca018ebdf86cef823e6d096cf730"


def verify_stack(sample):
    expected = dict(size=STACK_BYTES, locked=STACK_BYTES, lock_flag=True,
                    soft_limit=STACK_BYTES, hard_limit=STACK_BYTES)
    if sample != expected or any(type(sample[k]) is not type(v) for k, v in expected.items()):
        raise ValueError("different worker stack reservation")


def thread_masks(pid):
    return [sorted(os.sched_getaffinity(int(task.name))) for task in (Path("/proc") / str(pid) / "task").iterdir()]


class MailboxPlacement:
    """Construct after assigning enclave CPUs and before starting the epoch relay."""
    def __init__(self):
        self.cpu, self.core, self.relay = partition()

    def record_relay(self, relay_pid, cid, destination):
        with os.fdopen(os.pidfd_open(relay_pid), "rb", buffering=0) as handle:
            proc = Path("/proc") / str(relay_pid)
            argv = (proc / "cmdline").read_bytes().rstrip(b"\0").split(b"\0")
            if (proc / "comm").read_text().strip() != "nitro-relay" or argv[-1] != str(cid).encode():
                raise ValueError("unexpected listening relay")
            masks = thread_masks(relay_pid)
            if not masks or any(mask != self.relay for mask in masks):
                raise ValueError("listening relay threads differ from enrolled affinity")
            if select.select([handle], [], [], 0)[0]:
                raise ValueError("relay exited during startup observation")
        record = dict(cid=cid, observed_ns=time.monotonic_ns(), relay_threads=len(masks),
                      relay_cpus=self.relay, worker_core=self.core, worker_cpu=self.cpu)
        destination.write_text(json.dumps(record, indent=2) + "\n")


# Popen closes unrelated descriptors before running this single-threaded
# child. Normalize the model slot in the child and execute the code
# descriptor directly. Both roles then have the same native worker argv.
WORKER_BOOTSTRAP = """import fcntl
import os

cpu = os.environ.get("V3_MAILBOX_WORKER_CPU")
if cpu is not None:
    os.sched_setaffinity(0, {int(cpu)})

images = {}
for name in os.listdir("/proc/self/fd"):
    fd = int(name)
    if fd <= 2:
        continue
    try:
        target = os.readlink("/proc/self/fd/" + name)
    except FileNotFoundError:
        continue
    images[target] = fd
    os.set_inheritable(fd, False)

# Save the executable outside both destination slots before moving the model.
code = fcntl.fcntl(images["/memfd:v3_mailbox_worker (deleted)"], fcntl.F_DUPFD_CLOEXEC, 6)
os.dup2(images["/memfd:qwen-checkpoint (deleted)"], 4)
os.set_inheritable(4, True)
os.dup2(code, 5, inheritable=False)
os.execve(5, ["v3_mailbox_worker", "/proc/self/fd/4"], {})
"""


WORKER_BYTES = {WORKER: 1_644_112, FIXED_STACK_WORKER: 1_650_200}
CHECKPOINT_BYTES = 1_192_099_840


def image_seals():
    return fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL


@contextmanager
def sealed_image(path, size, expected_digest, name):
    fd = os.memfd_create(name, os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
    try:
        with path.open("rb", buffering=0) as source:
            remaining = size
            while remaining:
                copied = os.sendfile(fd, source.fileno(), None, min(remaining, 8 << 20))
                if not copied:
                    raise ValueError(f"truncated {name}")
                remaining -= copied
            if source.read(1):
                raise ValueError(f"oversized {name}")
        fcntl.fcntl(fd, fcntl.F_ADD_SEALS, image_seals())
        image = Path(f"/proc/self/fd/{fd}")
        if digest(image) != expected_digest:
            raise ValueError(f"different {name} digest")
        yield fd
    finally:
        os.close(fd)


def select_worker_pin(worker, allowed):
    size = worker.stat().st_size
    for pin in allowed:
        if WORKER_BYTES[pin] == size:
            return pin
    raise ValueError("unenrolled mailbox worker size")


def launch_worker(worker, weights, mailbox, worker_pin):
    if worker_pin not in WORKER_BYTES:
        raise ValueError("unenrolled mailbox worker")
    env = {}
    cpu = os.environ.get(WORKER_CPU)
    if cpu is not None:
        env[WORKER_CPU] = str(int(cpu))
        core = topology_for_cpu(int(cpu))["siblings"]
        if not set(core).isdisjoint(os.sched_getaffinity(0)):
            raise ValueError("public supervisor can run on the enrolled worker core")
    with sealed_image(worker, WORKER_BYTES[worker_pin], worker_pin, "v3_mailbox_worker") as code_fd:
        with sealed_image(weights, CHECKPOINT_BYTES, WEIGHTS, "qwen-checkpoint") as model_fd:
            command = [sys.executable, "-I", "-S", "-c", WORKER_BOOTSTRAP]
            flags = os.O_WRONLY | os.O_NONBLOCK | os.O_NOCTTY
            with os.fdopen(os.open(os.devnull, flags), "wb", buffering=0) as sink:
                device = os.fstat(sink.fileno())
                if not stat.S_ISCHR(device.st_mode) or device.st_rdev != os.makedev(1, 3):
                    raise ValueError("worker output requires the Linux null device")
                return subprocess.Popen(command, executable="/proc/self/exe", env=env,
                                        stdin=mailbox, stdout=sink, stderr=sink,
                                        pass_fds=(code_fd, model_fd))


@contextmanager
def ready_worker(process, mailbox, events):
    with os.fdopen(os.pidfd_open(process.pid), "rb", buffering=0) as worker_exit:
        # An exit without a readiness packet does not advance the startup timeout.
        mailbox.settimeout(60)
        if mailbox.recv(2) != b"R":
            raise ValueError("invalid worker startup datagram")
        exit_poll = select.poll()
        exit_poll.register(worker_exit, select.POLLIN)
        if exit_poll.poll(0):
            raise ValueError("worker exited during startup")
        record_worker(process, events)
        yield worker_exit


def locked_stack(pid):
    maps = (Path("/proc") / str(pid) / "smaps").read_text()
    stack = None
    in_stack = False
    for line in maps.splitlines():
        head, *rest = line.split()
        if "-" in head and not head.endswith(":"):
            in_stack = bool(rest and rest[-1] == "[stack]")
            if in_stack:
                if stack is not None:
                    raise ValueError("multiple worker stack mappings")
                stack = {}
        elif in_stack and head in ("Size:", "Locked:"):
            if len(rest) != 2 or rest[1] != "kB":
                raise ValueError("unexpected stack measurement unit")
            stack[head[:-1].lower()] = 1024 * int(rest[0])
        elif in_stack and head == "VmFlags:":
            stack["lock_flag"] = "lo" in rest
    if stack is None or set(stack) != {"size", "locked", "lock_flag"}:
        raise ValueError("missing worker stack measurements")
    stack["soft_limit"], stack["hard_limit"] = resource.prlimit(pid, resource.RLIMIT_STACK)
    return stack


def record_worker(process, events):
    cpu = os.environ.get(WORKER_CPU)
    if cpu is None:
        return
    masks = thread_masks(process.pid)
    if process.poll() is not None or not masks or any(mask != [int(cpu)] for mask in masks):
        raise ValueError("ready worker threads differ from enrolled affinity")
    topology = topology_for_cpu(int(cpu))
    events["worker_placement"] = dict(observed_ns=time.monotonic_ns(), threads=len(masks),
                                      topology=topology, allowed_cpus=[int(cpu)])
    if events.get("worker_sha256") == FIXED_STACK_WORKER:
        events["worker_placement"]["stack"] = locked_stack(process.pid)
        events["worker_placement"]["observed_ns"] = time.monotonic_ns()


def image_pins(fixed_stack=False):
    evidence = Path(__file__).resolve().parents[1] / "padded-x86-nitro/build-evidence.json"
    return {"worker": FIXED_STACK_WORKER if fixed_stack else WORKER, "relay": json.loads(evidence.read_bytes())["native_relay_sha256"]}


def sample_active(folder, relay_pid, worker_pid, *, fixed_stack=False):
    cid = json.loads((folder / "launch.json").read_bytes())["EnclaveCID"]
    record = {"cid": cid}
    pins = image_pins(fixed_stack)
    with ExitStack() as stack:
        handles = []
        for role, pid in (("relay", relay_pid), ("worker", worker_pid)):
            proc = Path("/proc") / str(pid)
            handle = os.pidfd_open(pid)
            stack.callback(os.close, handle)
            handles.append(handle)
            if digest(proc / "exe") != pins[role]:
                raise ValueError(f"unexpected {role} executable")
            if role == "relay" and (proc / "cmdline").read_bytes().rstrip(b"\0").split(b"\0")[-1] != str(cid).encode():
                raise ValueError("unexpected relay enclave CID")
            begin = time.monotonic_ns()
            masks = thread_masks(pid)
            if not masks or any(mask != masks[0] for mask in masks):
                raise ValueError(f"inconsistent {role} thread placement")
            record[role] = dict(sha256=pins[role], begin_ns=begin, locked_bytes=locked_bytes(pid),
                                allowed_cpus=masks[0], threads=len(masks), end_ns=time.monotonic_ns())
        if fixed_stack:
            record["worker"]["stack"] = locked_stack(worker_pid)
            record["worker"]["end_ns"] = time.monotonic_ns()
        if select.select(handles, [], [], 0)[0]:
            raise ValueError("process exited during placement observation")
    (folder / "active-placement.json").write_text(json.dumps(record, indent=2) + "\n")


def check_pair(cover, genuine, *, fixed_stack=False):
    placements = []
    for folder, worker_file in ((cover, "owner.json"), (genuine, "shadow.json")):
        def load(filename):
            return json.loads((folder / filename).read_bytes())

        relay = load("relay-placement.json")
        collector = load("collector-placement.json")
        owner = load(worker_file)
        worker = owner["worker_placement"]
        capped = owner.get("worker_sha256") == FIXED_STACK_WORKER
        if fixed_stack and not capped:
            raise ValueError("different worker at readiness")
        if capped:
            verify_stack(worker.get("stack"))
        topology = worker["topology"]
        trace = load("transport.json")
        cpus = relay["relay_cpus"]
        core = topology["siblings"]
        cpu = topology["cpu"]
        for mask in (cpus, core, topology["last_cache_cpus"], topology["numa_cpus"]):
            if (not mask or any(type(i) is not int or i < 0 for i in mask)
                    or mask != sorted(set(mask))):
                raise ValueError("noncanonical CPU set")
        if (cpu != relay["worker_cpu"] or worker["allowed_cpus"] != [cpu] or cpu not in core
                or core != relay["worker_core"]
                or collector["allowed_cpus"] != cpus or not set(core).isdisjoint(cpus)
                or not set(core) <= set(topology["last_cache_cpus"]) & set(topology["numa_cpus"])
                or relay["cid"] != load("result.json")["launch"]["EnclaveCID"]
                or min(worker["threads"], relay["relay_threads"]) < 1):
            raise ValueError("different or overlapping mailbox CPU placement")
        start = load("summary.json" if worker_file == "shadow.json" and "request_forwarded_ns" in trace
                     else "owner.json")["start_ns"]
        if worker["observed_ns"] > start:
            raise ValueError("worker placement sampled after client startup")
        for sample in (worker, collector):
            if not 0 < relay["observed_ns"] <= sample["observed_ns"] <= trace["challenge_forwarded_ns"]:
                raise ValueError("mailbox placement sample outside startup")
        if "request_forwarded_ns" in trace:
            from check_weight_slices import SIZE as weight_bytes
            active = load("active-placement.json")
            if active["cid"] != relay["cid"] or active["worker"]["locked_bytes"] < weight_bytes + WORKSPACE_BYTES:
                raise ValueError("different enclave or insufficient locked bytes during request")
            if capped:
                verify_stack(active["worker"].get("stack"))
            for role, pin in image_pins(capped).items():
                sample = active[role]
                if (sample["sha256"] != pin or sample["threads"] < 1
                        or sample["allowed_cpus"] != ([cpu] if role == "worker" else cpus)
                        or not trace["request_forwarded_ns"] <= sample["begin_ns"]
                        <= sample["end_ns"] <= trace["response_forwarded_ns"]):
                    raise ValueError(f"different {role} placement during request")
        placements.append((cpu, core, cpus, topology))
    if placements[0] != placements[1]:
        raise ValueError("genuine and cover mailbox CPU placements differ")
    cpu, core, cpus, topology = placements[0]
    print(f"worker CPU {cpu}, siblings {core}, {len(cpus)} disjoint relay CPUs; "
          f"{len(set(cpus).intersection(topology['last_cache_cpus']))} in worker cache domain, "
          f"{len(set(cpus).intersection(topology['numa_cpus']))} in worker NUMA node")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("relay").add_argument("command", nargs=argparse.REMAINDER)
    capture = modes.add_parser("capture")
    capture.add_argument("relay_pid", type=int)
    capture.add_argument("cid", type=int)
    capture.add_argument("evidence", type=Path)
    capture.add_argument("command", nargs=argparse.REMAINDER)
    sample = modes.add_parser("sample")
    sample.add_argument("--fixed-stack", action="store_true")
    sample.add_argument("folder", type=Path)
    sample.add_argument("relay_pid", type=int)
    sample.add_argument("worker_pid", type=int)
    args = parser.parse_args()
    if args.mode == "sample":
        sample_active(args.folder, args.relay_pid, args.worker_pid, fixed_stack=args.fixed_stack)
        raise SystemExit(0)
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("missing command to run")
    placement = MailboxPlacement()
    if args.mode == "capture":
        placement.record_relay(args.relay_pid, args.cid, args.evidence)
        os.environ[WORKER_CPU] = str(placement.cpu)
    os.sched_setaffinity(0, placement.relay)
    os.execvp(command[0], command)
