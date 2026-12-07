"""Reserve the original signed serial launch through trusted retirement."""
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
import fcntl
import json
import os
from pathlib import Path
import re
import runpy
import select
import stat
import tempfile
from threading import Lock

PROOF = Path(__file__).resolve().parents[1]
QUALIFY = runpy.run_path(str(PROOF / "padded-native-v2-serial-qualification/qualify.py"))
READINESS = PROOF / "padded-native-serial-launch-readiness/readiness.py"
DESCRIPTORS = runpy.run_path(str(PROOF / "padded-native-vsock-peer-custody/peer.py"))["RelayDescriptors"]
BASE, GATE, STOP = (QUALIFY[name] for name in ("BASE", "GATE", "STOP"))
CLAIM_PURPOSE = "fv-zdr/native-x86-padded-v2-host-launch-lease/v1"
RETIRE_PURPOSE = "fv-zdr/native-x86-padded-v2-host-launch-retirement/v1"
MAX_INVENTORY = 65536
ACTIVE = "active.json"
LOCK = "controller.lock"


@dataclass(frozen=True)
class ReadinessEvidence:
    """Original inventory files, independent digests and observer endorsement."""

    before: Path
    running: Path
    expected_before_sha256: str
    expected_running_sha256: str
    statement: Path
    observer_signature: Path


def durable_write(directory, name, payload):
    fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600,
                 dir_fd=directory)
    with os.fdopen(fd, "wb") as file:
        file.write(payload)
        file.flush()
        os.fsync(file.fileno())
    os.fsync(directory)


def exists(directory, name):
    try:
        os.stat(name, dir_fd=directory, follow_symlinks=False)
    except FileNotFoundError:
        return False
    return True


def host_lock(path, resources):
    directory = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
    resources.callback(os.close, directory)
    info = os.fstat(directory)
    if info.st_uid != os.geteuid() or info.st_mode & 0o077:
        raise ValueError("the controller directory must belong only to its trusted owner")
    lock = os.open(LOCK, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, 0o600,
                   dir_fd=directory)
    resources.callback(os.close, lock)
    info = os.fstat(lock)
    if not stat.S_ISREG(info.st_mode) or info.st_uid != os.geteuid() or info.st_mode & 0o077 or info.st_nlink != 1:
        raise ValueError("invalid trusted controller lock")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError as error:
        raise ValueError("another cooperating trusted controller holds the launch lease") from error
    if exists(directory, ACTIVE):
        raise ValueError("the earlier serial launch still needs trusted retirement")
    return directory


def start_ticks(relay):
    fd = os.open("stat", os.O_RDONLY | os.O_CLOEXEC, dir_fd=relay.proc)
    with os.fdopen(fd, encoding="ascii") as record:
        _, separator, fields = record.read().rpartition(") ")
    tail = fields.split()
    if not separator or len(tail) <= 19 or not tail[19].isdecimal():
        raise ValueError("invalid original relay start tick")
    return int(tail[19])


def launch_key(launch_id):
    if not isinstance(launch_id, str) or re.fullmatch(
            r"i-[0-9a-f]{17}-enc(?:0|[1-9a-f][0-9a-f]{0,15})", launch_id) is None:
        raise ValueError("expected the original canonical Nitro launch ID")
    return BASE["sha"](launch_id.encode("ascii"))


def lease_payload(installed, installation_signature_sha256, launch_sha256):
    return GATE.canonical({
        "purpose": CLAIM_PURPOSE,
        "installation_sha256": BASE["sha"](GATE.canonical(installed)),
        "installation_signature_sha256": installation_signature_sha256,
        "launch_sha256": launch_sha256,
        "enrollment": installed["enrollment"],
        "relay": installed["relay"],
        "observer_spki_der_sha256": installed["observer_spki_der_sha256"],
    })


def retirement_payload(launch_id, claim_sha256, inventory):
    rows = json.loads(inventory, object_pairs_hook=STOP["object_fields"])
    if (type(rows) is not list
            or any(type(row) is not dict or type(row.get("EnclaveID")) is not str for row in rows)):
        raise ValueError("expected a trusted Nitro enclave inventory")
    enclaves = [launch_key(row["EnclaveID"]) for row in rows]
    if len(set(enclaves)) != len(enclaves):
        raise ValueError("duplicate launch in the trusted Nitro inventory")
    if launch_key(launch_id) in enclaves:
        raise ValueError("the original enclave is still present in the trusted inventory")
    return GATE.canonical({
        "purpose": RETIRE_PURPOSE, "claim_sha256": claim_sha256, "inventory_sha256": BASE["sha"](inventory),
    })


def reserve(directory, *, launch, expected_launch_sha256, installation_signature, relay_pidfd, **inputs):
    """Authenticate the original guarded launch before consuming its one-use token."""
    with ExitStack() as resources:
        work = Path(resources.enter_context(tempfile.TemporaryDirectory(prefix="v2-host-lease-")))
        installed = QUALIFY["installation_statement"](work, keep_client=True, **inputs)
        relay = installed["relay"]
        if "enclave_cid" not in relay:
            raise ValueError("host custody requires the original signed VSOCK route")
        installation = GATE.canonical(installed)
        signature = QUALIFY["signed_snapshot"](work, "installation.json", installation,
                                                installation_signature, work / "operator.pub")
        launch_bytes = BASE["read_bounded"](launch, BASE["CAPTURE_LIMITS"]["launch.json"])
        if BASE["sha"](launch_bytes) != expected_launch_sha256:
            raise ValueError("original Nitro launch bytes differ from the independent digest")
        record = json.loads(launch_bytes, object_pairs_hook=STOP["object_fields"])
        launch_id = installed["enrollment"]["launch_id"]
        key = launch_key(launch_id)
        if (type(record) is not dict or record.get("EnclaveID") != launch_id
                or type(record.get("EnclaveCID")) is not int or record["EnclaveCID"] != relay["enclave_cid"]):
            raise ValueError("different installed Nitro launch ID or CID")
        launch_copy = work / "launch.json"
        launch_copy.write_bytes(launch_bytes)
        store = host_lock(directory, resources)
        spent = "spent-" + key + ".json"
        if exists(store, spent):
            raise ValueError("the original signed Nitro launch was already consumed")
        held = resources.enter_context(DESCRIPTORS(relay["pid"], relay_pidfd))
        if start_ticks(held) != relay["start_ticks"]:
            raise ValueError("held pidfd belongs to another authorized relay lifetime")
        held.live()
        payload = lease_payload(installed, signature, expected_launch_sha256)
        durable_write(store, ACTIVE, payload)
        durable_write(store, spent, payload)
        snapshots = dict(inputs, client=work / "client", policy=work / "policy.json",
                         operator_key=work / "operator.pub", observer_key=work / "observer.pub",
                         launch=launch_copy, relay_pidfd=held.pidfd,
                         installation_signature=work / "installation.json.sig")
        return Lease(resources.pop_all(), store, held, work, key, payload, snapshots)


class Lease:
    """One protected capture through the selected launcher and one retirement."""

    def __init__(self, resources, store, held, work, key, payload, arguments):
        self._resources = resources
        self._store = store
        self._held = held
        self._work = work
        self._key = key
        self._payload = payload
        self._arguments = arguments
        self._state = "reserved"
        self._lock = Lock()

    @property
    def claim_sha256(self):
        return BASE["sha"](self._payload)

    @property
    def claim_bytes(self):
        """The original immutable claim for a protected release witness."""
        return self._payload

    @property
    def capture_attempted(self):
        with self._lock:
            return self._state in ("running", "finished", "retired")

    @contextmanager
    def _active_claim(self):
        fd = os.open(ACTIVE, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=self._store)
        with os.fdopen(fd, "rb") as file:
            if not stat.S_ISREG(os.fstat(file.fileno()).st_mode) or file.read(len(self._payload) + 1) != self._payload:
                raise ValueError("the active latch no longer matches the original lease")
            yield Path("/proc/self/fd") / str(file.fileno())

    def _verify_readiness(self, evidence):
        if type(evidence) is not ReadinessEvidence:
            raise ValueError("expected original ReadinessEvidence for the protected capture")
        self._held.live()
        # Load lazily because the readiness verifier also uses custody helpers.
        verify = runpy.run_path(str(READINESS))["verify"]
        with self._active_claim() as claim:
            verify(**self._readiness_inputs(), lease_claim=claim, expected_lease_sha256=self.claim_sha256,
                   before=evidence.before, running=evidence.running,
                   expected_before_sha256=evidence.expected_before_sha256,
                   expected_running_sha256=evidence.expected_running_sha256, statement=evidence.statement,
                   observer_signature=evidence.observer_signature)
        self._held.live()

    def _readiness_inputs(self):
        installed = {name: value for name, value in self._arguments.items() if name != "relay_pidfd"}
        return dict(installed, expected_launch_sha256=json.loads(self._payload)["launch_sha256"])

    def readiness_statement(self, *, before, running, expected_before_sha256, expected_running_sha256):
        """Prepare the observer handoff from the original held lease."""
        with self._lock:
            if self._state != "reserved":
                raise ValueError("protected readiness precedes the original capture")
            prepare = runpy.run_path(str(READINESS))["prepare"]
            with self._active_claim():
                return prepare(**self._readiness_inputs(), relay_pidfd=self._held.pidfd, before=before,
                               running=running, expected_before_sha256=expected_before_sha256,
                               expected_running_sha256=expected_running_sha256)

    def capture(self, *, output, journal, timeout, register_stop=None, prompt_input_fd=None, stop_after_response=None,
                stop_on_complete_response=False, readiness=None):
        if not self._lock.acquire(blocking=False):
            raise ValueError("another lease operation holds the protected capture admission")
        try:
            if self._state != "reserved":
                raise ValueError("the one-use capture has already been attempted")
            if readiness is not None:
                self._verify_readiness(readiness)
            self._state = "running"
        finally:
            self._lock.release()
        try:
            self._held.live()
            QUALIFY["capture_authorized"](**self._arguments, output=output, journal=journal, timeout=timeout,
                                         register_stop=register_stop, prompt_input_fd=prompt_input_fd,
                                         stop_after_response=stop_after_response,
                                         stop_on_complete_response=stop_on_complete_response)
        finally:
            with self._lock:
                self._state = "finished"

    def _retirement(self, inventory):
        if self._state != "finished":
            raise ValueError("the original capture has not reached its end")
        watched = select.poll()
        watched.register(self._held.pidfd, select.POLLIN)
        if not any(flags & select.POLLIN and not flags & select.POLLNVAL for _, flags in watched.poll(0)):
            raise ValueError("the original held relay pidfd has not exited")
        raw = BASE["read_bounded"](inventory, MAX_INVENTORY)
        return retirement_payload(self._arguments["launch_id"], self.claim_sha256, raw)

    def retirement_statement(self, inventory):
        """Prepare the independent observer's statement over a post-exit inventory."""
        with self._lock:
            return self._retirement(inventory)

    def retire(self, inventory, observer_signature):
        """Clear the active latch after the original relay exit and independent signature."""
        with self._lock:
            payload = self._retirement(inventory)
            with self._active_claim():
                pass
            pin = QUALIFY["signed_snapshot"](self._work, "retirement.json", payload,
                                            observer_signature, self._work / "observer.pub")
            receipt = GATE.canonical({
                "retirement": json.loads(payload), "observer_signature_sha256": pin,
            })
            durable_write(self._store, "retired-" + self._key + ".json", receipt)
            os.unlink(ACTIVE, dir_fd=self._store)
            os.fsync(self._store)
            self._state = "retired"
            return receipt

    def close(self):
        with self._lock:
            if self._state == "running":
                raise ValueError("cannot close custody during the original capture")
            self._resources.close()
            self._state = "closed"

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()
