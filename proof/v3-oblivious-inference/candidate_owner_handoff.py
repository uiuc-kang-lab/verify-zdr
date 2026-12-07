"""Credentialed cover owner stream for an explicitly selected prepared client.

The owner uses the same immutable prompt bytes for admission and local reference computation.
The explicit canonical candidate role selects this class on fresh captures.
"""
from contextlib import ExitStack, contextmanager
from hmac import compare_digest
from io import FileIO
import json
import os
import socket
import time
import threading

from addressed_reference import DispatchReceiptReference, sealed_reference
from development_profiles import FIXTURE_CASES
from canonical_candidate_profile import UNIFORM_EXCHANGE_PROFILES, UNIFORM_DECODE_PROFILES, supervised_evidence
from notification_receiver import PASS_PIDFD, received_packet
from trusted_mailbox_epoch import encoded_body, encoder_pipe, preloaded_record, prepared_body, read_fixed_prompt_file, read_preloaded_record, start_encoder


ADMISSION_SHA256 = "8e75b9967d2560b4e403dcc2e0c2bd8a28fcafdd41171b37ec1f87d528c1e3ed"
ADMISSION_BYTES = 1383432
REFUSED_REQUEST = bytes(1052)


def exchange_decision(body):
    if len(body) != len(REFUSED_REQUEST):
        raise ValueError("encoder did not emit one fixed-width request")
    admitted = compare_digest(body[:4], b"V3Q1")
    refused = compare_digest(body, REFUSED_REQUEST)
    if not (admitted | refused):
        raise ValueError("encoder emitted an unrecognized request")
    return admitted


def fixed_encoder_decision(process, *, admission_only=False):
    # The pinned encoder writes one 1,052-byte record (below PIPE_BUF) and
    # exits. Keep one spare byte to distinguish a complete reply from overflow.
    width = 1 if admission_only else len(REFUSED_REQUEST)
    body = memoryview(bytearray(width+1))
    used = 0
    with FileIO(process.stdout.fileno(), "rb", closefd=False) as source:
        while used < len(body):
            count = source.readinto(body[used:])
            if count is None:
                raise BlockingIOError("owner encoder stdout would block")
            if count == 0:
                break
            used += count
    if used != width:
        raise ValueError("encoder did not emit one fixed-width request")
    if process.wait() != 0:
        raise ValueError("owner encoder failed")
    if admission_only:
        if body[0] > 1:
            raise ValueError("invalid owner admission bit")
        return bool(body[0])
    return exchange_decision(body[:-1])


@contextmanager
def pinned_owner_reference(binary, profile):
    pin = supervised_evidence(profile)["reference"]
    with sealed_reference(binary, pin["bytes"], pin["sha256"]) as fd:
        yield fd, pin["sha256"]


class CandidateOwnerReference(DispatchReceiptReference):
    def __init__(self, *args, encoder, private_prompt, encoder_fd=None, prompt_path=None, candidate_profile=None, fixed_prompt_file=False, pinned_reference=None, admission_fd=None, **kwargs):
        if (private_prompt is not None and type(private_prompt) is not bytes) or (prompt_path is not None and private_prompt is not None):
            raise ValueError("immutable private prompt bytes required")
        super().__init__(*args, private_prompt=private_prompt, **kwargs)
        # P may already be queued when a parent inspects the child pid. Linux
        # attaches sender identity when queuing the write, so arm before launch.
        self.port.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
        self.port.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
        from canonical_candidate_profile import candidate
        self.candidate_profile = candidate(candidate_profile).name
        if fixed_prompt_file and (self.candidate_profile not in UNIFORM_DECODE_PROFILES or prompt_path is None):
            raise ValueError("fixed private file requires the uniform decode owner")
        self.fixed_prompt_file = fixed_prompt_file
        self.pinned_reference = pinned_reference
        self.admission_fd = admission_fd
        if admission_fd is not None and (self.candidate_profile not in UNIFORM_DECODE_PROFILES or pinned_reference is None):
            raise ValueError("admission helper requires a presealed uniform decode owner")
        self.encoder = encoder
        self.prompt_path = prompt_path
        self.encoder_fd = encoder_fd
        self.owner_input = FIXTURE_CASES["boundary64"][0].encode() if private_prompt is None else private_prompt
        self.owner_record = None
        self.owner_events = dict(request_cue_ns=None, reply_buffer="shared-byte-v1")
        if pinned_reference is not None:
            self.owner_events["presealed_reference_fd"] = pinned_reference[0]
        self.owner_phase = "prompt"

    def supply(self, child, session, **kwargs):
        from canonical_candidate_profile import FIXED_ROUND_PROFILES
        if self.candidate_profile in FIXED_ROUND_PROFILES:
            from trusted_mailbox_epoch import FIXTURE_PROMPT_RECORDS
            self.port.sendall(FIXTURE_PROMPT_RECORDS["hello"])
        return super().supply(child, session, **kwargs)

    def owner_read(self, accepted, *, eof=False):
        with received_packet(self.port, demand=1, accepted=accepted, stream_eof=eof) as (data, stamp, pid, fd):
            if fd is None:
                return data, stamp, None, None
            inode = os.fstat(fd).st_ino
            if (pid, inode) != (self.client_pid, self.enrolled_inode):
                raise ValueError("owner byte from a different process")
            return data, stamp, pid, inode

    def acquire_reference(self, images):
        if self.pinned_reference is None:
            return super().acquire_reference(images)
        fd, self.binary_digest = self.pinned_reference
        return fd

    def model_input(self):
        if self.candidate_profile in UNIFORM_DECODE_PROFILES:
            if self.owner_record is None:
                raise ValueError("private owner record has not been prepared")
            return self.owner_record
        return super().model_input()

    def receive_ticket(self):
        if self.owner_phase != "prompt":
            raise ValueError("duplicate candidate owner exchange")
        self.owner_phase = "decision"
        self.owner_events.update(owner_tid=threading.get_native_id(), port_fd=self.port.fileno())
        self.owner_events["prompt_query_ns"] = self.owner_read((b"P",))[1]
        with ExitStack() as handles:
            try:
                encoder, fd = self.encoder, self.encoder_fd
                if self.candidate_profile in UNIFORM_DECODE_PROFILES:
                    if self.fixed_prompt_file:
                        self.owner_record = read_fixed_prompt_file(self.prompt_path)
                        self.private_prompt = self.prompt_path
                        self.owner_events["input_format"] = "fixed-record-v1"
                    elif self.prompt_path is None:
                        self.owner_record = preloaded_record(self.owner_input)
                    else:
                        with self.prompt_path.open("rb") as source:
                            self.owner_record = read_preloaded_record(source)
                        self.private_prompt = self.prompt_path
                    source = encoder_pipe(handles, self.owner_record)
                    reference = self.pinned_reference
                    if reference is None:
                        reference = handles.enter_context(pinned_owner_reference(self.binary, self.candidate_profile))
                    fd, pin = reference
                    if self.admission_fd is None:
                        self.owner_events["input_encoder_sha256"] = pin
                    else:
                        fd = self.admission_fd
                        self.owner_events.update(admission_helper_sha256=ADMISSION_SHA256, admission_fd=fd)
                    encoder = f"/proc/self/fd/{fd}"
                    self.owner_events["input_record_bytes"] = 65
                else:
                    if self.prompt_path is not None:
                        with self.prompt_path.open("rb") as source:
                            self.private_prompt = self.owner_input = source.read(65)
                    source = lambda: self.owner_input
                process = start_encoder(handles, encoder, source, pass_fds=() if fd is None else (fd,),
                                        candidate_profile=self.candidate_profile, admission_only=self.admission_fd is not None)
            except (OSError, ValueError):
                if self.candidate_profile in UNIFORM_EXCHANGE_PROFILES:
                    raise
                decision = False
            else:
                if self.candidate_profile in UNIFORM_DECODE_PROFILES:
                    decision = fixed_encoder_decision(process, admission_only=self.admission_fd is not None)
                    if self.admission_fd is None:
                        self.owner_events["encoder_read_buffer"] = "fixed-1053-v1"
                else:
                    body = encoded_body(process)
                    decision = (exchange_decision(body) if self.candidate_profile in UNIFORM_EXCHANGE_PROFILES
                                else prepared_body(body))
        if self.candidate_profile in UNIFORM_DECODE_PROFILES:
            self.owner_events["prompt_reply_start_ns"] = time.monotonic_ns()
        self.send_owner_bit(decision)
        self.owner_events.update(prompt_accepted=decision, prompt_decision_ns=time.monotonic_ns())
        if self.candidate_profile not in UNIFORM_EXCHANGE_PROFILES and not decision:
            self.owner_phase = "rejected"
            raise ValueError("candidate rejected private prompt before the cutoff exchange")
        # The worker sends A after the public request write. If that write
        # stalls or fails, the coordinator can send its zero ticket first.
        packet = self.owner_read((b"A", b"\0"))
        if packet[0] == b"A":
            self.owner_events["request_cue_ns"] = packet[1]
            ticket = super().receive_ticket()
            if ticket[0] > int(decision):
                raise ValueError("refused private input received a positive local ticket")
            self.owner_phase = "ticket"
            return ticket
        self.owner_phase = "zero-before-admission"
        return self.record_ticket(*packet)

    def check_ticket_eof(self):
        if self.owner_phase == "zero-before-admission":
            data, stamp, *_ = self.owner_read((b"A",), eof=True)
            if not data:
                self.owner_phase = "closed"
                return
            self.owner_events["request_cue_ns"] = stamp
        elif self.owner_phase not in ("ticket", "rejected"):
            raise ValueError("candidate owner stream ended in an incomplete phase")
        super().check_ticket_eof()
        self.owner_phase = "closed"


    def result(self, expected):
        event = super().result(expected)
        evidence = dict(profile=self.candidate_profile, pid=self.client_pid, process_inode=self.enrolled_inode,
                        ticket_observed_ns=self.ticket_receipt["observed_ns"], eof_ns=self.ticket_receipt["eof_ns"],
                        **self.owner_events)
        (self.path.parent/"candidate-owner.json").write_text(json.dumps(evidence,indent=2)+"\n")
        return event


def write_handoff_probe(tee):
    """Build --bin audit-handoff in this staged workspace, for offline controls."""
    client = tee/"nitro/src/bin/client.rs"
    source = client.read_text()
    if source.count("fn main() {") != 1:
        raise ValueError("unexpected staged candidate entry point")
    client.with_name("audit-handoff.rs").write_text(source.replace("fn main() {", "fn original_main() {") + '''
fn main() {
    let mut body=[0u8; confined_inference::v3_wire::REQUEST_BYTES];
    if prepare_cover(&mut body).is_err() { std::process::exit(2); }
    let mode = std::env::args().nth(1).unwrap();
    let completed = client_checkpoint::request(move || {
        if mode == "late" {
            let deadline = std::env::var("V3_CHECKPOINT_MONOTONIC_NS").unwrap().parse::<u64>().unwrap();
            let mut now = libc::timespec {tv_sec: 0, tv_nsec: 0};
            assert_eq!(unsafe {libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now)}, 0);
            let ns = now.tv_sec as u64 * 1_000_000_000 + now.tv_nsec as u64;
            std::thread::sleep(std::time::Duration::from_nanos((deadline + 500_000_000).saturating_sub(ns)));
        }
        if mode == "failed" { return Err(std::io::Error::other("simulated request failure")); }
        unbuffered(&std::io::stdin())?.write_all(b"A")?;
        Ok(())
    }, |_| true);
    if completed.is_err() { std::process::exit(1); }
}
''')
