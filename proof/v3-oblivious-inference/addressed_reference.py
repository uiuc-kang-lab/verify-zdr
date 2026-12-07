"""Live private Qwen record and one addressed recipient for a cover-worker fixture."""
from contextlib import ExitStack, nullcontext
import hashlib
from hmac import compare_digest
import json
import os
import select
from pathlib import Path
import re
import socket
import struct
import subprocess
import threading
import time
from typing import NamedTuple

from checkpoint_observer import CheckpointObserver, DISPATCH_DELAY_NS, RequestWake
from development_profiles import FIXTURE_CASES
from notification_receiver import readiness_byte

STANDBY_RETIRED = bytes(16)
REFUSED_EXIT_RECORD = b"V3A1" + bytes(12)
ADDRESSED_EXIT = "e7e2cd545b693ecd846904ce9943b0f4fe9c1a682d0d64561775786dd581962a"
GATED_EXIT = "e113ddf82b3d1792db69e5e0caf1a26d931634cd1764b84e18a7601c16b2deb8"
BALANCED_GATE = "4b59ef1117734ecab5a13c3a34fa692747322a2f2dff745836f09b6047b98e80"
GATED_IMAGES = (GATED_EXIT, BALANCED_GATE)
EXIT_IMAGES = {ADDRESSED_EXIT: 2_976_376, GATED_EXIT: 2_975_688, BALANCED_GATE: 2_975_768}
REFERENCE = "143e7af80025035016c385c23077af4db0c511b8be4fe9189302bf6270fbe48c"
FIXED_ROUND_REFERENCE = "e031147f52555eacd4b61b3a475bf18c4ea1d98ca01942aef7d973dc0c934e48"
REFERENCE_BUILDS = {REFERENCE, "c2246de570f8df3d6f74c6ad71b2737642fb92587b5d656b085267f92db33ff4",
                    "590cce239032d68f3486b55aa14684cf79618d58919635353cbf4d0deab3aed1"}
WEIGHTS = "a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9"


class SidecarCompletion(NamedTuple):
    positive: bool
    record: bytes
    pid: int
    status: int
    gate_observed: int
    begin: int
    end: int
    taken: int


# Network order, with the same field widths for either authenticated receipt.
_SIDECAR_REPORT = struct.Struct("!BIiQQQ16s")


def sidecar_report(completion):
    return _SIDECAR_REPORT.pack(completion.positive, completion.pid, completion.status, completion.gate_observed,
                                completion.begin, completion.end, completion.record).hex()


def check_presealed_sidecar(parent, child, fd):
    if type(fd) is not int or fd < 3:
        raise ValueError("invalid presealed sidecar descriptor")
    seals = r"F_SEAL_SEAL\|F_SEAL_SHRINK\|F_SEAL_GROW\|F_SEAL_WRITE"
    seal = rf"fcntl\({fd}, F_ADD_SEALS, {seals}\)\s+= 0"
    matches = [i for i, row in enumerate(parent) if re.fullmatch(seal, row)]
    birth = next((i for i, row in enumerate(parent) if row.startswith(("clone(", "clone3(", "vfork(", "fork("))), None)
    if len(matches) != 1 or birth is None or matches[0] >= birth:
        raise ValueError("sidecar image was not sealed before supervisor workers started")
    if any(row.startswith(f"close({fd})") for row in parent[matches[0]+1:birth]):
        raise ValueError("sidecar descriptor closed before supervisor workers started")
    if (len(child) < 2 or not re.fullmatch(rf"fcntl\({fd}, F_GETFD\)\s+= 0x1 \(flags FD_CLOEXEC\)", child[0])
            or not re.fullmatch(rf"fcntl\({fd}, F_SETFD, 0\)\s+= 0", child[1])):
        raise ValueError("sidecar child did not inherit the enrolled descriptor")


def check_early_decoder(parent, pid, client_pid):
    def birth(child):
        matches = [i for i,row in enumerate(parent) if "CLONE_THREAD" not in row and
                   re.fullmatch(rf"(?:clone3?|vfork|fork)\(.*\)\s+= {child}",row)]
        if len(matches) != 1:
            raise ValueError("missing or ambiguous decoder or client birth")
        return matches[0]
    decoder, client = birth(pid), birth(client_pid)
    if decoder >= client or any("CLONE_THREAD" in row and re.search(r"= [0-9]+$",row) for row in parent[:decoder]):
        raise ValueError("decoder did not start before the client and supervisor workers")
    return decoder, client


def read_addressed_report(path, checkpoint, *, capture=None, session_dir=None):
    record = json.loads(path.read_bytes())
    if "prelaunched_sidecar" in record and ("presealed_sidecar_fd" not in record or record["prelaunched_sidecar"] is not True):
        raise ValueError("prelaunched sidecar requires the retained sealed executable")
    if "sidecar_report_hex" not in record:
        if record.get("addressed_exit_sha256") in GATED_IMAGES:
            raise ValueError("missing receipt-gated sidecar completion report")
        return record
    raw = record["sidecar_report_hex"]
    stamps = record.get("sidecar_slot_ns")
    times = record["events"]
    derived = {"client_success_seen_ns", "slot_published_ns", "slot_taken_ns", "decoded_ns"}
    if (type(raw) is not str or re.fullmatch("[0-9a-f]{%d}" % (2*_SIDECAR_REPORT.size), raw) is None
            or not isinstance(stamps, list) or len(stamps) != 3 or any(type(t) is not int for t in stamps)
            or record.get("joined_handoff") != DIRECT_JOINED_HANDOFF or record.get("addressed_exit_sha256") not in EXIT_IMAGES
            or "refusal_work" in record or derived.intersection(times)):
        raise ValueError("malformed common sidecar report")
    reported_bit, pid, status, gate, begin, end, data = _SIDECAR_REPORT.unpack(bytes.fromhex(raw))
    seen, published, taken = stamps
    bit = checkpoint["bit"]
    if (reported_bit != bit or bit not in (0,1) or pid <= 0 or pid == checkpoint.get("sender_pid") or status not in (0,65)
            or gate != checkpoint["observed_ns"] or not gate <= seen <= published <= taken <= begin <= end
            or times["forwarded_ns"] > taken or times["decoder_started_ns"] > begin):
        raise ValueError("unqualified common sidecar report")
    record["reported_sidecar_pid"] = pid
    if record.get("addressed_exit_sha256") == BALANCED_GATE:
        record["reported_sidecar_status"] = status
    if capture is not None:
        session_dir = capture/"session" if session_dir is None else session_dir
        trace = capture/f"checkpoint.timer.{pid}"
        if not trace.is_file():
            raise ValueError("missing reported sidecar trace")
        rows = trace.read_text().splitlines()
        if not rows or re.fullmatch(rf"exit_group\({status}\)\s+= \?", rows[-1]) is None:
            raise ValueError("sidecar report differs from traced decoder exit")
        if "presealed_sidecar_fd" in record:
            from dispatcher_trace import children
            supervisor = json.loads((session_dir/"notification-reader.json").read_bytes())["pid"]
            parent = (capture/f"checkpoint.timer.{supervisor}").read_text().splitlines()
            check_presealed_sidecar(parent, rows, record["presealed_sidecar_fd"])
            tid = record.get("sidecar_launch_tid")
            if "prelaunched_sidecar" in record:
                if (record["prelaunched_sidecar"] is not True or record["addressed_exit_sha256"] not in GATED_IMAGES
                        or tid != supervisor):
                    raise ValueError("different prelaunched sidecar")
                check_early_decoder(parent, pid, checkpoint["sender_pid"])
            else:
                if type(tid) is not int or tid not in children(parent):
                    raise ValueError("unknown sidecar launch thread")
                launch = (capture/f"checkpoint.timer.{tid}").read_text().splitlines()
                if not launch or any("F_ADD_SEALS" in row for row in launch):
                    raise ValueError("unexpected sidecar seal on the request thread")
        if record["addressed_exit_sha256"] in GATED_IMAGES:
            ticket = json.loads((session_dir/"local-ticket.json").read_bytes())
            sampled = ticket["sampled_ns"]
            prepared = times.get("prepared_ns")
            if ("presealed_sidecar_fd" not in record or ticket["bit"] != bit
                    or (prepared is None or prepared > sampled) and data != REFUSED_EXIT_RECORD
                    or prepared is not None and prepared < sampled and data.hex() != record["record_hex"]):
                raise ValueError("gated frame differs from the cutoff snapshot")
    if bit:
        if data.hex() != record["record_hex"] or ("private_text_present" in record
                and record["private_text_present"] is not (status == 0)):
            raise ValueError("different admitted sidecar report")
        times.update(client_success_seen_ns=seen, slot_published_ns=published, slot_taken_ns=taken, decoded_ns=end)
    else:
        if record["addressed_exit_sha256"] in GATED_IMAGES:
            # The newest wire record carries the frozen source on either gate.
            if data != REFUSED_EXIT_RECORD and data.hex() != record["record_hex"]:
                raise ValueError("different gated sidecar snapshot")
            data = REFUSED_EXIT_RECORD
        if data != REFUSED_EXIT_RECORD or status != 65:
            raise ValueError("different refused sidecar report")
        record["refusal_work"] = dict(decoder_pid=pid, input_hex=data.hex(), exit_code=status,
                                      gate_observed_ns=gate, begin_ns=begin, end_ns=end)
    return record


def reference_allowed(pin, profile=None):
    from canonical_candidate_profile import FIXED_ROUND_PROFILES, supervised_evidence
    if profile in FIXED_ROUND_PROFILES:
        return pin == supervised_evidence(profile)["reference"]["sha256"]
    return pin in REFERENCE_BUILDS


def digest_size(path):
    h = hashlib.sha256()
    size = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1<<20),b""):
            h.update(block)
            size += len(block)
    return h.hexdigest(), size


def digest(path):
    return digest_size(path)[0]


def private_input(source, candidate_profile=None):
    from canonical_candidate_profile import UNIFORM_EXCHANGE_PROFILES
    if isinstance(source,bytes):
        data=source
    else:
        with source.open("rb") as stream:
            data=stream.read(65)
    if candidate_profile in UNIFORM_EXCHANGE_PROFILES:
        return data[:65]
    if len(data)>64:
        raise ValueError("addressed prompt exceeds 64 bytes")
    data.decode("utf-8")
    return data


def executable_options(code_fd):
    if code_fd is None:
        return {}
    return dict(executable=f"/proc/self/fd/{code_fd}", pass_fds=(code_fd,), env={})


def sealed_reference(binary, size, pin):
    from mailbox_placement import sealed_image
    return sealed_image(binary, size, pin, "v3-private-reference")


def pinned_checkpoint(weights):
    from immutable_checkpoint import immutable_checkpoint
    from mailbox_placement import CHECKPOINT_BYTES
    return immutable_checkpoint(weights, CHECKPOINT_BYTES, WEIGHTS)


def helper_input(prompt, candidate_profile):
    from canonical_candidate_profile import PRELOADED_PROFILES
    if candidate_profile in PRELOADED_PROFILES:
        from trusted_mailbox_epoch import preloaded_record
        return preloaded_record(prompt)
    return prompt


def prepare_record(binary,weights,prompt,code_fd=None,weights_fd=None):
    options = executable_options(code_fd)
    if weights_fd is not None:
        weights = f"/proc/self/fd/{weights_fd}"
        options["pass_fds"] = (*options.get("pass_fds", ()), weights_fd)
    record = subprocess.run([binary,"prepare",weights],input=prompt,
                            capture_output=True,check=True,timeout=240,**options).stdout
    if len(record)!=16 or record[:4]!=b"V3A1":
        raise ValueError("malformed private padded record")
    return record


def open_process(binary,stdout=subprocess.PIPE,code_fd=None):
    return subprocess.Popen([binary,"open"],stdin=subprocess.PIPE,stdout=stdout,
                            stderr=subprocess.PIPE,**executable_options(code_fd))


def decode_record(binary,record,read_report=None,child=None,count_before_wait=False,code_fd=None):
    if len(record)!=16:
        raise ValueError("private reader requires one complete record")
    if child is None and read_report is None:
        opened=subprocess.run([binary,"open"],input=record,capture_output=True,timeout=15,**executable_options(code_fd))
    else:
        with (open_process(binary,code_fd=code_fd) if child is None else nullcontext(child)) as proc:
            try:
                if read_report is None:
                    out,err=proc.communicate(input=record,timeout=15)
                else:
                    from dispatcher_reads import collect
                    proc.stdin.write(record)
                    proc.stdin.close()
                    proc.stdin=None
                    out,err=collect(proc,time.monotonic()+15,read_report,count_before_wait)
                opened=subprocess.CompletedProcess(proc.args,proc.returncode,out,err)
            finally:
                if proc.poll() is None:
                    proc.kill()
    return opened.stdout if decoder_accepted(opened) else None


def framed_gate(profile):
    from canonical_candidate_profile import BALANCED_GATE_PROFILES, FRAMED_PROFILES
    if profile not in FRAMED_PROFILES:
        raise ValueError("expected a framed recipient profile")
    if profile in BALANCED_GATE_PROFILES:
        return "v3-addressed-balanced-gate", BALANCED_GATE
    return "v3-addressed-gate", GATED_EXIT


def check_exit_selection(helper, candidate_profile, role, reference, gated):
    from canonical_candidate_profile import COMMON_REFUSAL_RECIPIENT, FRAMED_PROFILES, UNIFORM_EXCHANGE_PROFILES
    if helper is None:
        return None
    pin = digest(helper)
    if candidate_profile in FRAMED_PROFILES:
        if pin != framed_gate(candidate_profile)[1] or not gated or role not in ("cover", "genuine") or bool(reference) != (role == "cover"):
            raise ValueError("framed recipient requires its enrolled receipt gate")
        return pin
    if pin == BALANCED_GATE or (pin == GATED_EXIT and candidate_profile != COMMON_REFUSAL_RECIPIENT) or (candidate_profile not in UNIFORM_EXCHANGE_PROFILES or role != "cover"
            or not reference or not gated or pin not in EXIT_IMAGES):
        raise ValueError("addressed exit requires the pinned helper and the receipt-gated uniform exchange cover")

    return pin


def sealed_exit_helper(path, pin=ADDRESSED_EXIT):
    return sealed_reference(path, EXIT_IMAGES[pin], pin)


def open_exit_helper(path, stdout=subprocess.PIPE, *, sealed_fd=None, pin=ADDRESSED_EXIT):
    image = sealed_exit_helper(path, pin) if sealed_fd is None else nullcontext(sealed_fd)
    with image as fd:
        return subprocess.Popen([path], stdin=subprocess.PIPE, stdout=stdout,
                                stderr=subprocess.PIPE, **executable_options(fd))


def sidecar_identity_matches(positive, record, frozen):
    # Compare both references even when the frozen snapshot is absent.
    return (positive & (record is frozen)) | ((not positive) & (record is REFUSED_EXIT_RECORD))


def addressed_exit_accepted(opened):
    if opened.stderr:
        raise ValueError("unexpected addressed decoder diagnostic")
    accepted = opened.returncode == 0
    refused = (opened.returncode == 65) & (not opened.stdout)
    if not (accepted | refused):
        opened.check_returncode()
        raise ValueError("incomplete addressed decoder status")
    return accepted


def decoder_accepted(opened):
    # The enrolled example reports ordinary parser/tokenizer refusals through
    # Rust's Result termination. Keep signals, runtime errors and partial I/O
    # out of the semantic no-text case.
    if opened.returncode==1 and not opened.stdout and opened.stderr in (
            b'Error: "no answer"\n', b'Error: "InvalidToken"\n', b'Error: "OutputTooSmall"\n'):
        return False
    opened.check_returncode()
    return True


def open_record(binary,record):
    return decode_record(binary,record) or b""


def answer_text(answer):
    try:
        return answer.decode("utf-8")
    except UnicodeDecodeError:
        return None


DIRECT_JOINED_HANDOFF = "direct-slot-v1"


class AddressedReference(CheckpointObserver):
    defer_validation=False
    direct_joined_handoff=False

    def __init__(self,path,seconds,binary,start_ns=None,private_prompt=None,*,socket_path=None):
        self.private_prompt = private_prompt
        self.binary = binary
        self.reference_images = None
        weights = Path(__file__).resolve().parents[2]/".tools/qwen3/weights.bf16"
        self.weights = weights
        # The shared-clock profile starts the public transport independently
        # of private reference setup. Its producer validates both pins before
        # executing the reference or publishing any genuine record.
        self.validate_in_producer = self.defer_validation or start_ns is not None
        if not self.validate_in_producer:
            self.validate_reference()
        super().__init__(path,seconds,start_ns=start_ns,socket_path=socket_path)
        self.lock = threading.Lock()
        self.ready_record = self.record = self.receipt = None
        self.prepared_before_deadline = False
        self.events = {}
        self.joined_slot = None
        self.tx,self.rx = (None,None) if self.direct_joined_handoff else socket.socketpair(socket.AF_UNIX,socket.SOCK_DGRAM)
        self.announced = threading.Event()
        self.private_answer = None
        self.private_text_present = False
        self.count_before_wait = False
        self.forward_reader = self.forward_writer = None
        self.read_report = None
        self.addressed_exit_helper = None
        self.addressed_exit_fd = None
        self.addressed_exit_pin = ADDRESSED_EXIT
        self.sidecar_source = self.sidecar_snapshot = REFUSED_EXIT_RECORD
        self.qualified_gate = None
        self.sidecar_completion = None
        self.sidecar_slot_times = None
        self.forwarded_or_closed = threading.Event()
        self.decoder_child = None
        self.prelaunched_sidecar = False
        self.consumer = threading.Thread(target=self.consume,daemon=True)
        self.producer = threading.Thread(target=self.prepare,daemon=True)

    def __enter__(self):
        self.consumer.start()
        self.producer.start()
        return super().__enter__()

    def validate_reference(self):
        self.binary_digest=digest(self.binary)
        if not reference_allowed(self.binary_digest, getattr(self,"candidate_profile",None)) or digest(self.weights)!=WEIGHTS:
            raise ValueError("different private reference executable or model")

    def prepare(self):
        if self.validate_in_producer:
            self.validate_reference()
        self.prepare_verified()

    def model_input(self):
        prompt=(private_input(self.private_prompt, getattr(self, "candidate_profile", None)) if self.private_prompt is not None
                else FIXTURE_CASES["boundary64"][0].encode())
        return helper_input(prompt,getattr(self,"candidate_profile",None))

    def prepare_verified(self, code_fd=None, weights_fd=None):
        record=prepare_record(self.binary,self.weights,self.model_input(),code_fd,weights_fd)
        with self.lock:
            self.record = record
            self.mark_prepared(time.monotonic_ns())
            self.commit()

    def mark_prepared(self, stamp):
        # Called under the producer lock, after installing its record.
        if self.addressed_exit_pin in GATED_IMAGES:
            self.sidecar_source = self.record
        self.events["prepared_ns"] = stamp
        self.prepared_before_deadline = stamp < self.deadline

    def commit(self):
        if self.receipt is not None and self.record is not None:
            now = time.monotonic_ns()
            self.events["join_ns"] = now
            if now < self.deadline:
                self.ready_record = self.record
                self.events["commit_ns"] = now

    def forwarded(self,report,capture):
        if not report["receipt_matches_observed_response"]:
            raise ValueError("missing matched cover receipt")
        capture.seek(-32,2)
        if self.forward_reader is not None:
            # The dispatcher's readiness query uses its local ticket. Only
            # the relay writes this receipt, and result() reads it after join.
            self.receipt=capture.read(32).hex()
            self.events["forwarded_ns"]=time.monotonic_ns()
            if self.addressed_exit_helper is not None:
                self.forwarded_or_closed.set()
        else:
            with self.lock:
                self.receipt = capture.read(32).hex()
                self.events["forwarded_ns"] = time.monotonic_ns()
                self.commit()

    def bit(self):
        with self.lock:
            if time.monotonic_ns()<self.deadline:
                raise ValueError("premature readiness query")
            return int(self.ready_record is not None)

    def receive(self):
        super().receive()
        self.announced.set()
        if self.message and self.message[0]==b"\x01" and self.bit():
            if self.tx.send(self.ready_record)!=16:
                raise ValueError("short addressed record delivery")
            self.events["private_send_return_ns"] = time.monotonic_ns()

    def consume(self):
        if not self.announced.wait(250) or not self.message:
            return
        self.consume_announced()

    def consume_announced(self):
        if self.message[0]==b"\x00":
            if self.forward_reader is None:
                self.private_answer=b""
            return
        record = self.take_record()
        if record is None:
            return
        self.decode_delivery(record)

    def take_record(self):
        self.rx.settimeout(20)
        record=self.rx.recv(17)
        self.events["private_read_return_ns"]=time.monotonic_ns()
        return record

    def check_delivery(self, record):
        expected = self.ready_record
        if self.direct_joined_handoff:
            # The producer publishes this exact immutable bytes object into the slot.
            matches = record is expected and record is not None
        else:
            # recv creates a separate bytes object for the bounded datagram.
            matches = isinstance(expected, bytes) and compare_digest(record, expected)
        if not matches:
            raise ValueError("different private delivery")

    def decode_delivery(self,record):
        self.check_delivery(record)
        if self.forward_reader is None:
            decoded=decode_record(self.binary,record,self.read_report,self.decoder_child,self.count_before_wait)
            self.private_text_present=decoded is not None
            self.private_answer=decoded or b""
        else:
            proc=self.decoder_child
            _,err=proc.communicate(input=record,timeout=15)
            accepted = addressed_exit_accepted if self.addressed_exit_helper is not None else decoder_accepted
            self.private_text_present=accepted(subprocess.CompletedProcess(proc.args,proc.returncode,None,err))
        self.events["decoded_ns"]=time.monotonic_ns()

    def result(self,expected):
        event = super().result(expected)
        self.producer.join()
        retired="retired_without_record_ns" in self.events
        if self.receipt is None or (self.record is None and not (retired and event["bit"]==0)):
            raise ValueError("missing genuine computation or addressed receipt")
        self.consumer.join()
        refusal_work = None
        if self.addressed_exit_helper is not None:
            completed = self.sidecar_completion
            if completed is None or completed.positive != bool(event["bit"]):
                raise ValueError("missing or mismatched addressed decoder completion")
            if self.sidecar_slot_times is not None:
                common_report = sidecar_report(completed)
            elif completed.positive:
                self.events["slot_taken_ns"] = completed.taken
                self.events["decoded_ns"] = completed.end
            else:
                refusal_work = dict(decoder_pid=completed.pid, input_hex=completed.record.hex(),
                                    exit_code=completed.status, gate_observed_ns=completed.gate_observed,
                                    begin_ns=completed.begin, end_ns=completed.end)
        if self.rx is not None:
            self.rx.setblocking(False)
            try:
                self.rx.recv(17)
            except BlockingIOError:
                pass
            else:
                raise ValueError("unexpected private datagram")
        elif self.joined_slot is not None:
            raise ValueError("unconsumed joined record")
        evidence = dict(binary=self.binary_digest, weights=WEIGHTS, receipt=self.receipt, record_hex=None if retired else self.record.hex(),
                        events=self.events)
        if self.direct_joined_handoff:
            evidence["joined_handoff"] = DIRECT_JOINED_HANDOFF
        if self.addressed_exit_helper is not None:
            evidence["addressed_exit_sha256"] = self.addressed_exit_pin
            if self.sidecar_slot_times is not None:
                evidence["sidecar_report_hex"] = common_report
                if self.addressed_exit_fd is not None:
                    evidence["presealed_sidecar_fd"] = self.addressed_exit_fd
                    if self.prelaunched_sidecar:
                        evidence["prelaunched_sidecar"] = True
                        evidence["sidecar_launch_tid"] = os.getpid()
                    else:
                        evidence["sidecar_launch_tid"] = self.request_wake.thread.native_id
                evidence["sidecar_slot_ns"] = [*self.sidecar_slot_times, completed.taken]
            if refusal_work is not None:
                evidence["refusal_work"] = refusal_work
        if self.reference_images is not None:
            evidence["reference_images"] = self.reference_images
        if self.forward_reader is not None:
            evidence["reader_after_forward"]=True
        if getattr(self,"fixed_reads",None) is not None:
            self.pending_addressed_evidence=(event,evidence)
        else:
            self._write_addressed_answer(event,evidence)
        return event

    def finish_fixed_reads(self):
        event,evidence=self.pending_addressed_evidence
        self.private_answer=self.fixed_reads.finish(self.read_report)
        self._write_addressed_answer(event,evidence)
        del self.pending_addressed_evidence

    def _write_addressed_answer(self,event,evidence):
        answer = self.private_answer
        if self.forward_reader is not None:
            missing_decode = (self.sidecar_slot_times is None) & bool(event["bit"]) & ("decoded_ns" not in self.events)
            if missing_decode | ((not self.private_text_present) & bool(answer)):
                raise ValueError("inconsistent forwarded reader delivery")
        if answer is None or ((not event["bit"]) & bool(answer)):
            raise ValueError("incorrect addressed private answer")
        if self.private_prompt is None and (bool(event["bit"]) & (answer != FIXTURE_CASES["boundary64"][1].encode())):
            raise ValueError("incorrect addressed private answer")
        evidence["answer"]=answer_text(answer)
        if self.read_report:
            evidence.update(self.read_report)
        if self.private_prompt is not None:
            evidence.update(private_input=True,answer_hex=answer.hex(),private_text_present=self.private_text_present)
        (self.path.parent/"addressed-reference.json").write_text(json.dumps(evidence,indent=2)+"\n")

    def __exit__(self,*args):
        if self.tx is not None:
            self.tx.close()
            self.rx.close()
        super().__exit__(*args)


def witness_close(pid,session,deadline, *, require_transport=False, traced_masks=False):
    def watch():
        trace = session.parent/f"checkpoint.timer.{pid}"
        while time.monotonic_ns()<deadline:
            rows = trace.read_text().splitlines() if trace.exists() else []
            child = next((m for r in rows if (m:=re.fullmatch(r"clone(?:3)?\(.*\)\s+= (\d+)",r))),None)
            if child:
                tid = int(child[1])
                path = session.parent/f"checkpoint.timer.{tid}"
                events = path.read_text().splitlines() if path.exists() else []
                if traced_masks:
                    from cover_transport import THREAD_START, THREAD_END
                    if events and THREAD_START.fullmatch(events[0]):
                        events=events[1:]
                    if len(events)>=2 and THREAD_END.fullmatch(events[-2]) and re.fullmatch(r"exit\(0\)\s+= \?",events[-1]):
                        events=events[:-2]
                    elif events and THREAD_END.fullmatch(events[-1]):
                        events.pop()
                if events and re.fullmatch(r"exit\(0\)\s+= \?",events[-1]):
                    events.pop()
                close = re.fullmatch(r"close\((\d+)\)\s+= 0",events[-1]) if events else None
                if close and require_transport:
                    first = re.match(r"sendto\((0x[0-9a-f]+),", events[0])
                    if first is None or int(first[1],16) != int(close[1]):
                        close = None
                if close:
                    evidence=dict(pid=pid,tid=tid,transport_fd=int(close[1]),seen_ns=time.monotonic_ns())
                    (session/"completed-response.json").write_text(json.dumps(evidence,indent=2)+"\n")
                    return
            time.sleep(.05)
    thread=threading.Thread(target=watch,daemon=True)
    thread.start()
    return thread


def check_refusal_work(record, checkpoint, capture):
    work = record["refusal_work"]
    fields = {"decoder_pid","input_hex","exit_code","gate_observed_ns","begin_ns","end_ns"}
    if not isinstance(work,dict) or set(work) != fields:
        raise ValueError("malformed addressed refusal work")
    pid = work["decoder_pid"]
    observed = checkpoint["observed_ns"]
    if (checkpoint["bit"] != 0 or not 0 < checkpoint["sender_pid"]
            or checkpoint["sender_inode"] != checkpoint["enrolled_inode"] or pid == checkpoint["sender_pid"]
            or work["gate_observed_ns"] != observed or work["input_hex"] != REFUSED_EXIT_RECORD.hex()
            or work["exit_code"] != 65 or not all(type(work[k]) is int for k in fields-{"input_hex"})
            or pid <= 0 or not max(record["events"]["forwarded_ns"],record["events"]["decoder_started_ns"],
                                    observed+checkpoint["publication_delay_ns"]) <= work["begin_ns"] <= work["end_ns"]
            or record.get("private_text_present",False) or record["answer"] != ""):
        raise ValueError("unqualified addressed refusal work")
    # Original tracer discloses widths, return codes and fd numbers; the
    # constant input bytes are bound by the selected host code and sealed replay.
    lines = (capture/f"checkpoint.timer.{pid}").read_text().splitlines()
    rows = [r for r in lines if re.match(r"read\(0,|write\(|writev\(|exit_group\(",r)]
    width = 17 if record.get("addressed_exit_sha256") in GATED_IMAGES else 16
    if (len(rows) != 3 or not re.fullmatch(rf"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= {width:#x}",rows[0])
            or not re.fullmatch(r"write\(0x1, 0x[0-9a-f]+, 0\)\s+= 0",rows[1])
            or not re.fullmatch(r"exit_group\(65\)\s+= \?",rows[2]) or lines[-1] != rows[2]):
        raise ValueError("different completed refusal reader syscalls")


def check(session,result,report,private_prompt=None,reference_binary=None,trace=None,reference_checkpoint=None,*,candidate_cover=False,candidate_profile=None,addressed_exit_helper=None,capture=None):
    from development_profiles import COVER_CLIENTS, LOCAL_RECEIPT_CLIENTS, DISPATCH_COVER
    dispatcher = DISPATCH_COVER
    if candidate_cover:
        from canonical_candidate_profile import candidate
        dispatcher = candidate(candidate_profile).client
        if report["client_sha256"] != dispatcher:
            raise ValueError("different canonical cover executable")
    record = read_addressed_report(session/"addressed-reference.json",result["checkpoint"],
                                   capture=capture if capture is not None else session.parent)
    if ("addressed_exit_sha256" in record) != (addressed_exit_helper is not None):
        raise ValueError("addressed exit evidence and replay selection differ")
    if addressed_exit_helper is not None and (record["addressed_exit_sha256"] not in EXIT_IMAGES
            or digest(addressed_exit_helper) != record["addressed_exit_sha256"] or not candidate_cover):
        raise ValueError("different addressed exit helper")
    policy = json.loads((session/"policy.json").read_bytes())["manifest"]
    times = record["events"]
    checkpoint = result["checkpoint"]
    cover = result["prearmed"]["cover_transport"]
    bit = checkpoint["bit"]
    start,cut = checkpoint["start_ns"],checkpoint["deadline_ns"]
    prompt=FIXTURE_CASES["boundary64"][0].encode()
    expected_record=bytes.fromhex("563341310000000200000011000001e8")
    expected_answer=FIXTURE_CASES["boundary64"][1].encode() if bit else b""
    expected_present=bool(bit)
    retired="retired_without_record_ns" in times
    images=record.get("reference_images")
    direct = "joined_handoff" in record or "joined_handoff" in checkpoint
    if direct and (record.get("joined_handoff") != DIRECT_JOINED_HANDOFF
            or checkpoint.get("joined_handoff") != DIRECT_JOINED_HANDOFF
            or report["client_sha256"] != dispatcher or "publication_delay_ns" not in checkpoint):
        raise ValueError("invalid direct joined handoff profile")
    published = "slot_published_ns" if direct else "private_send_return_ns"
    taken = "slot_taken_ns" if direct else "private_read_return_ns"
    if "reference_images" in record:
        modes = {"standby-record"} if "standby_signal_ns" in times else {"validated-path","immutable-fd"}
        if (report["client_sha256"] != dispatcher or "publication_delay_ns" not in checkpoint
                or not {"request_forwarded_ns","startup_wake_ns","decoder_started_ns"} <= times.keys()
                or not isinstance(images,dict)
                or set(images) != {"executable","checkpoint"} or images["executable"] != "sealed-memfd"
                or type(images["checkpoint"]) is not str or images["checkpoint"] not in modes):
            raise ValueError("invalid gated reference image binding")
    if reference_checkpoint is not None and (images is None or images["checkpoint"] != "immutable-fd"):
        raise ValueError("explicit model source requires an immutable direct checkpoint capture")
    if retired and (bit or "standby_signal_ns" not in times or not record.get("private_input")
                    or record.get("record_hex") is not None or not (session/"scheduled-retirement.json").is_file()):
        raise ValueError("retired result requires a scheduled miss with no record")
    recomputed_immutable = False
    if private_prompt is not None or reference_binary is not None or "private_input" in record:
        known_input = (images is not None and images["checkpoint"] == "immutable-fd"
                       and "private_input" not in record and private_prompt is None)
        if reference_binary is None or (not known_input and
                (private_prompt is None or record.get("private_input") is not True)):
            raise ValueError("private-input replay requires its prompt and pinned reference binary")
        repository = Path(__file__).resolve().parents[2]
        if reference_checkpoint is not None:
            weights = reference_checkpoint
        elif candidate_cover and images is not None and images["checkpoint"] == "validated-path":
            from canonical_candidate_profile import ordinary_weights
            weights = ordinary_weights(repository)
        else:
            weights = repository/".tools/qwen3/weights.bf16"
        replay_pin, size = digest_size(reference_binary)
        if not reference_allowed(record["binary"], candidate_profile) or replay_pin!=record["binary"]:
            raise ValueError("different private replay executable")
        with ExitStack() as snapshots:
            code_fd = None
            weights_fd = None
            if images is not None:
                code_fd = snapshots.enter_context(sealed_reference(reference_binary, size, replay_pin))
            if images is not None and images["checkpoint"] == "immutable-fd":
                weights_fd = snapshots.enter_context(pinned_checkpoint(weights))
            elif digest(weights) != WEIGHTS:
                raise ValueError("different private replay model")
            if not known_input:
                prompt=private_input(private_prompt, candidate_profile)
            expected_record=None if retired else prepare_record(reference_binary,weights,helper_input(prompt,candidate_profile),code_fd,weights_fd)
            decoded=decode_record(reference_binary,expected_record,code_fd=code_fd) if bit else None
            if addressed_exit_helper is not None:
                pin = record["addressed_exit_sha256"]
                if pin in GATED_IMAGES:
                    raw = bytes.fromhex(record["sidecar_report_hex"])[-16:]
                    wire = bytes([bit]) + raw
                else:
                    wire = expected_record if bit else REFUSED_EXIT_RECORD
                with open_exit_helper(addressed_exit_helper, pin=pin) as proc:
                    out, err = proc.communicate(wire, timeout=15)
                    opened = subprocess.CompletedProcess(proc.args, proc.returncode, out, err)
                    sidecar = out if addressed_exit_accepted(opened) else None
                    if sidecar != decoded:
                        raise ValueError("addressed exit result differs from enrolled reference")
            recomputed_immutable = weights_fd is not None
        expected_present=decoded is not None
        expected_answer=decoded or b""
        if not known_input and record.get("answer_hex")!=expected_answer.hex():
            raise ValueError("different private recipient bytes")
    if "sidecar_slot_ns" in record:
        stamps = record["sidecar_slot_ns"]
        if (not direct or addressed_exit_helper is None or checkpoint.get("sender_exit_receipts") != "both"
                or not isinstance(stamps,list) or len(stamps)!=3 or any(type(t) is not int for t in stamps)):
            raise ValueError("different fixed-width sidecar slot profile")
        observed, published_ns, taken_ns = stamps
        if (not checkpoint["observed_ns"]+checkpoint["publication_delay_ns"] <= observed <= published_ns <= taken_ns
                or times["forwarded_ns"] > taken_ns
                or (bit and stamps != [times.get("client_success_seen_ns"), times.get("slot_published_ns"), times.get("slot_taken_ns")])
                or (not bit and taken_ns > record.get("refusal_work",{}).get("begin_ns",-1))):
            raise ValueError("different fixed-width sidecar slot order")
    if ("refusal_work" in record) != (addressed_exit_helper is not None and bit == 0):
        raise ValueError("missing or unexpected addressed refusal work")
    if "refusal_work" in record:
        check_refusal_work(record, checkpoint, capture if capture is not None else session.parent)
    if "private_text_present" in record and record["private_text_present"] is not expected_present:
        raise ValueError("different private text presence")
    if ((not candidate_cover and report["client_sha256"] not in COVER_CLIENTS) or not reference_allowed(record["binary"], candidate_profile)
            or record["receipt"]!=result["receipt_sha256_of_response"]
            or record["weights"]!=WEIGHTS or policy["model_sha256"]!=WEIGHTS
            or record["record_hex"]!=(None if retired else expected_record.hex())
            or record["answer"]!=answer_text(expected_answer)
            or result["cover_client_stdout"]!=""
            or any(type(t) is not int or t<start for t in times.values())):
        raise ValueError("different addressed record, recipient or authenticated profile")
    if candidate_cover or report["client_sha256"] in LOCAL_RECEIPT_CLIENTS:
        local = cover["local_receipt_bit"]
        prepared = not retired and times["prepared_ns"] < cut
        fields = {"forwarded_ns", "retired_without_record_ns" if retired else "prepared_ns"}
        if bit:
            fields.update((published,taken,"decoded_ns"))
            if not (checkpoint["observed_ns"] <= times[published]
                    and checkpoint["observed_ns"] <= times[taken] <= times["decoded_ns"]):
                raise ValueError("private delivery precedes notification")
        joined={}
        if "sidecar_report_hex" in record:
            joined["common_sidecar_report"] = True
            if "presealed_sidecar_fd" in record:
                joined["presealed_sidecar_fd"] = record["presealed_sidecar_fd"]
            joined["reported_sidecar_exit"] = (record["reported_sidecar_pid"], 0 if expected_present else 65)
        if "sidecar_slot_ns" in record:
            joined["sidecar_slot_ns"] = record["sidecar_slot_ns"]
        if direct:
            joined["joined_handoff"] = DIRECT_JOINED_HANDOFF
            if bit and "client_success_seen_ns" not in times:
                raise ValueError("direct joined delivery lacks client success")
        if images is not None:
            joined["reference_images"] = images
        if recomputed_immutable:
            joined["immutable_checkpoint_recomputed"] = True
        if "private_text_present" in record:
            joined["private_text_present"]=record["private_text_present"]
        if "decoder_started_ns" in times:
            if report["client_sha256"]!=dispatcher or (
                    "standby_signal_ns" not in times and times["decoder_started_ns"]>times["prepared_ns"]):
                raise ValueError("different protected decoder startup order")
            fields.add("decoder_started_ns")
            joined["decoder_start_before_cutoff_ns"]=cut-times["decoder_started_ns"]
        if "request_forwarded_ns" in times:
            from checkpoint_observer import request_brackets
            sent,response_read,_=request_brackets(report,trace)
            early = record.get("prelaunched_sidecar") is True
            if ("decoder_started_ns" not in times or not sent<=times["request_forwarded_ns"]<=response_read
                    or (early and not times["decoder_started_ns"]<=sent)
                    or (not early and times["request_forwarded_ns"]>times["decoder_started_ns"])):
                raise ValueError("private startup outside public request and response calls")
            if "startup_wake_ns" in times:
                wake=times["startup_wake_ns"]
                if wake<times["request_forwarded_ns"] or (not early and wake>times["decoder_started_ns"]):
                    raise ValueError("private worker wake outside decoder startup")
                fields.add("startup_wake_ns")
                joined["startup_wake_after_request_ns"]=wake-sent
                if not early:
                    joined["decoder_started_after_response_read_entry_ns"]=times["decoder_started_ns"]-response_read
            elif times["decoder_started_ns"]>response_read:
                raise ValueError("synchronous decoder start follows response read")
            fields.add("request_forwarded_ns")
            joined["request_signal_after_send_ns"]=times["request_forwarded_ns"]-sent
            if early:
                joined["decoder_started_before_request_ns"]=sent-times["decoder_started_ns"]
                joined["prelaunched_sidecar"]=True
            else:
                joined["decoder_started_after_request_ns"]=times["decoder_started_ns"]-sent
            joined["request_to_response_read_ns"]=response_read-sent
        if "standby_signal_ns" in times:
            from standby_worker import replay as replay_standby
            if "request_forwarded_ns" not in fields:
                raise ValueError("standby worker requires the public request signal")
            joined["standby_worker"]=replay_standby(session,times,report,trace)
            fields.add("standby_signal_ns")
            if "standby_return_ns" in times:
                fields.add("standby_return_ns")
        elif (session/"isolated-worker.json").exists() or (session/"relay-placement.json").exists():
            raise ValueError("unbound standby evidence")
        if "client_success_seen_ns" in times:
            observed=times["client_success_seen_ns"]
            if observed < checkpoint["observed_ns"] + checkpoint.get("publication_delay_ns",0):
                raise ValueError("joined-client observation precedes receipt publication gate")
            if "publication_signal_ns" in checkpoint and checkpoint["publication_signal_ns"][1]>observed:
                raise ValueError("publication signal bracket ends after joined-client observation")
            if "publication_ns" in checkpoint and checkpoint["publication_ns"][1]>observed:
                raise ValueError("publication bracket ends after joined-client observation")
            if (report["client_sha256"]!=dispatcher or not bit or report["client_exit"]!=0
                    or not checkpoint["observed_ns"]<=observed<=times[published]
                    or not times[published]<=times[taken]):
                raise ValueError("private delivery lacks preceding public observation and joined client success")
            fields.add("client_success_seen_ns")
            joined["client_success_seen_before_" + published]=times[published]-observed
        if "private_output_reads" in record:
            after_forward=record.get("reader_after_forward",False)
            if type(after_forward) is not bool or report["client_sha256"]!=dispatcher:
                raise ValueError("invalid dispatcher reader profile")
            if (bit or not after_forward) and "client_success_seen_ns" not in times:
                raise ValueError("reference pipe reads require a joined positive dispatcher")
            from dispatcher_reads import check as check_reads
            gate=times[taken] if bit else checkpoint["observed_ns"]
            origin=times["forwarded_ns"] if after_forward else gate
            reads=check_reads(record["private_output_reads"],expected_answer,origin,gate)
            if "refusal_work" in record and reads["eof_ns"] < record["refusal_work"]["begin_ns"]:
                raise ValueError("addressed EOF precedes the completed zero-gate input")
            if after_forward:
                from commit_observer import send_indices
                last=send_indices(trace,"receipt")[1]
                base=report.get("request_trace_origin_ns",report.get("checkpoint_clock_origin_ns"))
                if (type(base) is not int or origin<base+trace["observer_monotonic_brackets_ns"][last][1]
                        or "select_start_ns" not in reads or reads["final_writer_close_upper_ns"]<gate):
                    raise ValueError("reader or final hangup precedes its authorization")
                joined["reader_after_forward"]=True
            elif reads["eof_ns"]>times["decoded_ns"]:
                raise ValueError("reference decoder finished before private output EOF")
            joined["private_output_reads"]=reads
            if bit:
                joined["addressed_record_received_ns"]=gate
        witness=session/"private-decoder-entry.json"
        if witness.exists()!=(session/"private-decoder.trace").exists():
            raise ValueError("incomplete prestarted decoder evidence")
        if witness.exists():
            from prestarted_decoder import check as check_decoder
            joined["prestarted_decoder"]=check_decoder(session,record,report,expected_answer)
        if set(times) != fields or bit != int(local and prepared):
            raise ValueError("different one-shot local receipt and record decision")
        return dict(cover_prompt=report["prompt"],genuine_prompt_bytes=len(prompt),bit=bit,
                    decoded_private_answer=record["answer"],receipt_sha256=record["receipt"],
                    local_receipt_bit=local,**({} if retired else dict(prepared_before_cutoff_ns=cut-times["prepared_ns"])),**joined)
    last=max(times["forwarded_ns"],times["prepared_ns"])
    join = times.get("join_ns",times.get("commit_ns"))
    if join is not None and (type(join) is not int or join<last):
        raise ValueError("invalid protected callback time")
    if bit:
        expected_keys={"forwarded_ns","prepared_ns","commit_ns","private_send_return_ns"}
        if "join_ns" in times:
            expected_keys.add("join_ns")
            if join!=times["commit_ns"]:
                raise ValueError("protected commit differs from the callback clock")
        if "private_read_return_ns" in times:
            expected_keys.update(("private_read_return_ns","decoded_ns"))
            if not checkpoint["observed_ns"]<=times["private_read_return_ns"]<=times["decoded_ns"]:
                raise ValueError("invalid addressed receive ordering")
        if (set(times)!=expected_keys
                or not last<=times["commit_ns"]<cut<=cover["supplied_ns"]<=checkpoint["observed_ns"]<=times["private_send_return_ns"]
                or not start<=cover["cover_socket_closed_by_ns"]<cut):
            raise ValueError("positive addressed disclosure lacks an on-time record and cover transport")
    elif set(times)!={"forwarded_ns","prepared_ns","join_ns"} or join is None or join<cut:
        raise ValueError("zero-bit fixture lacks an observed late callback")
    return dict(cover_prompt=report["prompt"], genuine_prompt_bytes=len(prompt), decoded_private_answer=record["answer"],
                bit=bit, prerequisite_margin_ns=cut-last, receipt_sha256=record["receipt"],
                **({"committed_before_cutoff_ns":cut-times["commit_ns"]} if bit else {}))


class LocalReceiptReference(AddressedReference):
    """The only query into the protected epoch carries the simulator's own local ticket."""
    def __init__(self,path,seconds,binary,start_ns=None,private_prompt=None,*,socket_path=None):
        super().__init__(path,seconds,binary,start_ns=start_ns,private_prompt=private_prompt,socket_path=socket_path)
        self.port,self.client_end=socket.socketpair()
        self.port.settimeout(seconds+20)
        self.authorized=None
        self._owner_reply = bytearray(1)

    def commit(self):
        # Preparation can precede or follow receipt forwarding. This protected
        # slot records readiness by the original cutoff independently of both.
        pass

    def bit(self):
        with self.lock:
            if self.authorized is None:
                raise ValueError("no completed local ticket exchange")
            return self.authorized

    def receive_ticket(self):
        return self.port.recv(1)

    def send_owner_bit(self, bit):
        # Only the ticket worker writes this buffer. Each blocking send
        # completes before the same worker prepares its next reply.
        self._owner_reply[0] = bit
        self.port.sendall(self._owner_reply)

    def supply(self,child,session,watch_pending=True,watch_notification=False):
        self.client_end.close()
        def exchange():
            try:
                ticket=self.receive_ticket()
            except (OSError, ValueError):
                if self.direct_joined_handoff and self.closing:
                    return
                raise
            with self.lock:
                if self.direct_joined_handoff and self.closing:
                    return
                if not readiness_byte(ticket):
                    raise ValueError("missing local receipt ticket")
                sampled=time.monotonic_ns()
                if sampled<self.deadline or self.authorized is not None:
                    raise ValueError("unexpected protected cutoff query")
                self.authorized = ticket[0] & self.prepared_before_deadline
                # This private snapshot and the ticket are frozen under the same
                # lock. Only the checked positive receive path may publish it.
                self.ready_record = self.record
                if self.addressed_exit_pin in GATED_IMAGES:
                    self.sidecar_snapshot = self.sidecar_source
            sent=time.monotonic_ns()
            self.send_owner_bit(self.authorized)
            evidence=dict(client_pid=child.pid,local_receipt=ticket[0],sampled_ns=sampled,
                          supplied_ns=sent,bit=self.authorized)
            (session/"local-ticket.json").write_text(json.dumps(evidence,indent=2)+"\n")
            if watch_notification:
                from prearmed_trace import witness_notification
                witness_notification(child.pid,session)
            if watch_pending and ticket==b"\x00":
                from cover_transport import pending_response
                obs=pending_response(session.parent,child.pid,private_write=True)
                (session/"pending-response.json").write_text(json.dumps(obs,indent=2)+"\n")
        worker=threading.Thread(target=exchange,daemon=True)
        worker.start()
        return worker

    def __exit__(self,*args):
        self.client_end.close()
        self.port.close()
        super().__exit__(*args)

class DispatchReceiptReference(LocalReceiptReference):
    """Private delivery needs both the public byte and a successful joined client."""
    defer_validation=True
    release_delay_ns = DISPATCH_DELAY_NS

    def __init__(self,*args,private_read_chunks=False,count_before_wait=False,direct_joined_handoff=False,**kwargs):
        self.direct_joined_handoff=direct_joined_handoff
        super().__init__(*args,**kwargs)
        self.count_before_wait=count_before_wait
        self.read_report={} if private_read_chunks else None
        if private_read_chunks:
            rd,wr=os.pipe()
            self.forward_reader=os.fdopen(rd,"rb",buffering=0)
            self.forward_writer=os.fdopen(wr,"wb",buffering=0)
        self.child=None
        self.ticket_worker=None
        self.closing=False
        self.closed=False
        self.teardown_lock=threading.RLock()
        self.prepare_code=None
        self.immutable_direct_checkpoint=False
        self.standby=Path("/standby-port")
        self.grant_fd=None
        self.stop_record=None
        self.request_wake=RequestWake(self.start_after_request)

    def validate_notification(self, data):
        if data[0] != self.bit():
            raise ValueError("notification differs from the latched local ticket")

    def receive_ticket(self):
        from notification_receiver import receive_packet
        return DispatchReceiptReference.record_ticket(self, *receive_packet(self.port))

    def record_ticket(self, ticket, stamp, pid, inode):
        if pid != self.client_pid or inode != self.enrolled_inode:
            raise ValueError("ticket byte from a different process")
        self.ticket_receipt = dict(bit=ticket[0], observed_ns=stamp, pid=pid, inode=inode)
        return ticket

    def enroll_client(self, pid):
        with self.teardown_lock:
            if self.closing:
                raise ValueError("closed addressed epoch")
            self._enroll_client(pid, self._qualify_ticket_endpoint)

    def _qualify_ticket_endpoint(self, pid, inode):
        from notification_receiver import PASS_PIDFD
        from ticket_endpoint import check, observe
        self.port.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
        self.port.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
        evidence = observe(pid, inode, self.client_end, self.port, self.socket)
        check(evidence, pid, inode)
        (self.path.parent/"ticket-endpoint.json").write_text(json.dumps(evidence,indent=2)+"\n")

    def __enter__(self):
        if self.direct_joined_handoff:
            with self.teardown_lock:
                if self.closing or self.request_wake.thread.ident is not None:
                    raise ValueError("addressed epoch can only start once")
                return self._start_dispatch()
        return self._start_dispatch()

    def _start_dispatch(self):
        try:
            if self.standby.is_dir():
                self.grant_fd=os.open(self.standby/"grant",os.O_WRONLY|os.O_NONBLOCK)
                self.request_wake.grant_fd=self.grant_fd
                self.stop_record=os.pipe()
                self.producer.start()
            if (self.direct_joined_handoff and self.addressed_exit_pin in GATED_IMAGES
                    and self.addressed_exit_fd is not None and self.forward_writer is not None):
                self.start_decoder(None)
                self.prelaunched_sidecar = True
            self.request_wake.__enter__()
            return CheckpointObserver.__enter__(self)
        except BaseException:
            self.__exit__(None,None,None)
            raise

    def request_forwarded(self):
        if self.direct_joined_handoff:
            with self.teardown_lock:
                if self.closing:
                    raise ValueError("closed addressed epoch")
                self.request_wake.request_forwarded()
            return
        self.request_wake.request_forwarded()

    def acquire_reference(self, images):
        if self.public_received.delay_ns:
            self.binary_digest, size = digest_size(self.binary)
        else:
            self.binary_digest = digest(self.binary)
        if not reference_allowed(self.binary_digest, getattr(self, "candidate_profile", None)):
            raise ValueError("different private decoder executable")
        if self.public_received.delay_ns:
            return images.enter_context(sealed_reference(self.binary, size, self.binary_digest))

    def start_decoder(self, code_fd):
        try:
            output = subprocess.PIPE if self.forward_writer is None else self.forward_writer
            self.decoder_child = (open_exit_helper(self.addressed_exit_helper, output, sealed_fd=self.addressed_exit_fd)
                                  if self.addressed_exit_helper is not None else open_process(self.binary, output, code_fd))
        finally:
            if self.forward_writer is not None:
                self.forward_writer.close()
        self.events["decoder_started_ns"] = time.monotonic_ns()

    def start_after_request(self):
        if self.direct_joined_handoff and self.closing:
            return
        with ExitStack() as images:
            try:
                code_fd = self.acquire_reference(images)
            except BaseException:
                if self.forward_writer is not None:
                    self.forward_writer.close()
                raise
            if code_fd is not None:
                self.reference_images = {"executable":"sealed-memfd"}
                if self.grant_fd is not None:
                    self.reference_images["checkpoint"] = "standby-record"
            if not self.prelaunched_sidecar:
                self.start_decoder(code_fd)
            self.consumer.start()
            if self.grant_fd is None:
                # The producer may outlive this callback at any host stop.
                if code_fd is not None:
                    self.prepare_code = os.fdopen(os.dup(code_fd), "rb", buffering=0)
                try:
                    self.producer.start()
                except BaseException:
                    if self.prepare_code is not None:
                        self.prepare_code.close()
                    raise

    def collect_forwarded(self,deadline,reader=None):
        source=self.forward_reader if reader is None else reader
        if getattr(self,"fixed_reads",None) is not None:
            self.fixed_reads.take(source,deadline)
            return
        from dispatcher_reads import collect_stream
        self.private_answer=collect_stream(source,deadline,self.read_report,self.count_before_wait)

    def consume(self):
        try:
            super().consume()
        finally:
            # Close unused stdin on an abandoned delivery or a historical zero gate.
            if self.forward_reader is not None and self.decoder_child.poll() is None:
                try:
                    self.decoder_child.communicate(timeout=15)
                except subprocess.TimeoutExpired:
                    self.decoder_child.kill()
                    self.decoder_child.communicate()
                    raise

    def prepare(self):
        if self.stop_record is None:
            if self.prepare_code is not None:
                with self.prepare_code as image:
                    if self.immutable_direct_checkpoint:
                        with pinned_checkpoint(self.weights) as weights_fd:
                            self.prepare_verified(image.fileno(),weights_fd)
                        self.reference_images["checkpoint"] = "immutable-fd"
                    else:
                        if digest(self.weights) != WEIGHTS:
                            raise ValueError("different private reference model")
                        self.prepare_verified(image.fileno())
                        self.reference_images["checkpoint"] = "validated-path"
                return
            return super().prepare()
        fd=os.open(self.standby/"record",os.O_RDONLY|os.O_NONBLOCK)
        try:
            scheduled=(self.standby/"cleanup-eof").exists()
            ready=select.select([fd,self.stop_record[0]],[],[],None if scheduled else 240)[0]
            if self.stop_record[0] in ready:
                return
            if not ready:
                raise TimeoutError("standby record unavailable")
            record=os.read(fd,17)
            if len(record) != 16:
                raise ValueError("invalid standby record width")
            retired = compare_digest(record, STANDBY_RETIRED) & scheduled
            prepared = compare_digest(record[:4], b"V3A1")
            if not (prepared | retired):
                raise ValueError("invalid standby record")
            with self.lock:
                observed = time.monotonic_ns()
                if retired:
                    self.events["retired_without_record_ns"] = observed
                else:
                    self.record = record
                    self.mark_prepared(observed)
        finally:
            os.close(fd)

    def result(self,expected):
        self.events.update(self.request_wake.result())
        event = super().result(expected)
        # All client activity has finished. An extra byte, timeout or reset
        # cannot certify a complete one-byte input stream.
        self.check_ticket_eof()
        self.ticket_receipt["eof_ns"] = time.monotonic_ns()
        (self.path.parent/"ticket-stream.json").write_text(json.dumps(self.ticket_receipt,indent=2)+"\n")
        return event

    def check_ticket_eof(self):
        if self.port.recv(1) != b"":
            raise ValueError("extra bytes on the local ticket stream")

    def __exit__(self,*args):
        if not self.direct_joined_handoff:
            self.request_wake.__exit__(*args)
            self._close_dispatch_resources(*args)
            return
        # Wait for startup before inspecting the workers it may have spawned.
        # A repeated exit must never unlink the next epoch's socket pathname.
        with self.teardown_lock:
            if self.closed:
                return
            with self.lock:
                self.closing=True
                if self.addressed_exit_helper is not None:
                    self.forwarded_or_closed.set()
            try:
                self.request_wake.__exit__(*args)
            finally:
                self._close_dispatch_resources(*args)
                self.closed=True

    def _close_dispatch_resources(self,*args):
        if self.stop_record is not None:
            read_fd,write_fd=self.stop_record
            os.close(write_fd)
            if self.producer.ident is not None:
                self.producer.join()
            os.close(read_fd)
            self.stop_record=None
        if self.grant_fd is not None:
            if self.direct_joined_handoff:
                self.request_wake.grant_fd=None
            os.close(self.grant_fd)
            self.grant_fd=None
        if self.direct_joined_handoff:
            # The public endpoint receive and pidfd wait retain their original
            # bounded kernel timeouts. The consumer may be inside communicate.
            # Never close its decoder streams while it can still use them.
            if self.ticket_worker is not None and self.ticket_worker.is_alive():
                self.port.shutdown(socket.SHUT_RD)
            if self.consumer.is_alive():
                self.announced.set()
            for worker in (self.ticket_worker,self.thread,self.producer,self.consumer):
                if worker is not None and worker.ident is not None:
                    worker.join()
            self.joined_slot=self.ready_record=self.record=self.sidecar_completion=None
            self.sidecar_source = self.sidecar_snapshot = REFUSED_EXIT_RECORD
        if self.decoder_child is not None:
            if self.decoder_child.poll() is None:
                self.decoder_child.kill()
            self.decoder_child.__exit__(*args)
        if self.forward_reader is not None:
            self.forward_reader.close()
            self.forward_writer.close()
        super().__exit__(*args)

    def supply(self,child,session,**kwargs):
        with self.lock:
            if self.closing or self.child is not None or child.pid != self.client_pid:
                raise ValueError("expected the enrolled dispatcher child exactly once")
            # Only the exchange started below can authorize a positive notification.
            self.child=child
            if self.direct_joined_handoff:
                self.ticket_worker=super().supply(child,session,**kwargs)
                return self.ticket_worker
        return super().supply(child,session,**kwargs)

    def join_sender(self):
        return self.child.wait() == 0

    def receive(self):
        try:
            gate = self.confirm_gate if self.addressed_exit_helper is not None else None
            authorized = self.receive_and_wait_for_sender_exit(on_gate=gate, on_exit=self.join_sender)
            if self._wait_both_receipts and gate is not None and self.direct_joined_handoff:
                self.publish_sidecar_slot(authorized)
                return
            if not authorized:
                return
            self.events["client_success_seen_ns"]=time.monotonic_ns()
            if self.direct_joined_handoff:
                if self.closing:
                    return
                if type(self.ready_record) is not bytes or len(self.ready_record)!=16:
                    raise ValueError("invalid frozen addressed record")
                self.joined_slot = self.ready_record
                self.events["slot_published_ns"] = time.monotonic_ns()
            else:
                if self.tx.send(self.ready_record)!=16:
                    raise ValueError("short addressed record delivery")
                self.events["private_send_return_ns"]=time.monotonic_ns()
        finally:
            self.announced.set()

    def publish_sidecar_slot(self, authorized):
        with self.lock:
            if self.closing or self.qualified_gate is None:
                return
            positive = self.qualified_gate[0] == b"\1"
            if positive != authorized:
                return
            observed = time.monotonic_ns()
            if self.addressed_exit_pin in GATED_IMAGES:
                record = self.sidecar_snapshot
                if positive & (record is not self.ready_record):
                    raise ValueError("positive gate lacks its frozen snapshot")
            else:
                record = (REFUSED_EXIT_RECORD, self.ready_record)[positive]
            if type(record) is not bytes or len(record) != 16:
                raise ValueError("invalid frozen sidecar record")
            self.joined_slot = record
            self.sidecar_slot_times = (observed, time.monotonic_ns())

    def take_record(self):
        if not self.direct_joined_handoff:
            return super().take_record()
        # The sole producer sets announced after publishing the frozen bytes.
        # Only the addressed consumer can take the slot.
        record = self.joined_slot
        self.joined_slot = None
        if self.closing or "slot_published_ns" not in self.events:
            return None
        if record is not None:
            self.events["slot_taken_ns"] = time.monotonic_ns()
        return record

    def confirm_gate(self, data, observed):
        # Called after authenticated recvmsg, local-ticket validation and the
        # visibility gate, while the sender's enrolled pidfd is still held.
        with self.lock:
            if not self.closing and self.authorized == data[0]:
                self.qualified_gate = (data, observed)

    def consume_announced(self):
        if self.addressed_exit_helper is not None:
            data, observed = self.message
            positive = data == b"\x01"
            if self.qualified_gate != (data, observed):
                return
            self.forwarded_or_closed.wait()
            with self.lock:
                if self.closing or self.receipt is None:
                    return
                if self._wait_both_receipts and self.direct_joined_handoff:
                    record = self.joined_slot
                    self.joined_slot = None
                    if self.sidecar_slot_times is None or record is None:
                        return
                else:
                    slot = self.joined_slot
                    record = (REFUSED_EXIT_RECORD, slot)[positive]
                    published = "slot_published_ns" in self.events
                    self.joined_slot = (slot, None)[positive]
                    if (positive & (not published)) | (record is None):
                        return
                if self.addressed_exit_pin in GATED_IMAGES:
                    if record is not self.sidecar_snapshot:
                        raise ValueError("different gated sidecar snapshot")
                    wire = data + record
                else:
                    if not sidecar_identity_matches(positive, record, self.ready_record):
                        raise ValueError("different private delivery")
                    wire = record
                taken = time.monotonic_ns()
                proc = self.decoder_child
                begin = time.monotonic_ns()
                _,err = proc.communicate(input=wire,timeout=15)
                accepted = addressed_exit_accepted(subprocess.CompletedProcess(proc.args,proc.returncode,None,err))
                end = time.monotonic_ns()
                if accepted & (not positive):
                    raise ValueError("dummy refusal accepted as an answer")
                self.private_text_present = accepted
                self.sidecar_completion = SidecarCompletion(positive, record, proc.pid, proc.returncode,
                                                            observed, begin, end, taken)
            return
        if not self.direct_joined_handoff and self.message[0]!=b"\x00" and "private_send_return_ns" not in self.events:
            return
        super().consume_announced()


def hold_forwarding(relay, signal, report, origin):
    """Hold the final frame until the public checkpoint datagram arrives."""
    send = relay.sendall
    report["held_receipt_clock_origin_ns"] = origin
    def after_checkpoint(data):
        if report["stage"] == "forward_receipt" and not signal.public_received.wait(240):
            raise ValueError("public checkpoint absent while holding receipt")
        send(data)
    relay.sendall = after_checkpoint
