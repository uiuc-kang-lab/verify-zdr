"""Offline computed-record control for the candidate cover owner and cutoff.

Pass --model-reference BINARY --weights CHECKPOINT to the owner handoff
preflight. The sealed helper reads the same private prompt the owner admits.
Only the separate checkpoint test worker and its local receipt are fixtures.
"""
from contextlib import contextmanager
import platform
import subprocess
import time

from addressed_reference import WEIGHTS, decoder_accepted, digest
from candidate_owner_handoff import CandidateOwnerReference
from mailbox_placement import CHECKPOINT_BYTES, sealed_image

# Static x86-64 image from the verified canonical helper build.
REFERENCE = "a625a1dbc259dc178cb7987b96f8a01ae5a3f3ce22dd5747286888c776b28fc0"
NATIVE_ARM_CONTROL = "07bd41beac395ecb80ecad05c38a38f419367dbb26e537a1f75072f82a19c380"
PROMPT = "Привет!".encode()


@contextmanager
def model_executor(binary, weights, runner):
    pin = digest(binary)
    if pin == NATIVE_ARM_CONTROL and platform.machine() == "aarch64":
        runner = []
    elif pin != REFERENCE:
        raise ValueError("unknown model control executable for this host")
    with sealed_image(binary, binary.stat().st_size, pin, "canonical-model-control") as code_fd, \
            sealed_image(weights, CHECKPOINT_BYTES, WEIGHTS, "qwen-checkpoint") as model_fd:
        program = [*runner, f"/proc/self/fd/{code_fd}"]

        def execute(operation, data):
            if operation == "prepare":
                args = ["prepare", f"/proc/self/fd/{model_fd}"]
            elif operation == "open":
                args = ["open"]
            else:
                raise ValueError("unsupported model control operation")
            return subprocess.run([*program, *args], input=data, capture_output=True,
                                  pass_fds=(code_fd, model_fd), timeout=600)
        yield pin, execute


class ComputedOwnerControl(CandidateOwnerReference):
    """Use the credentialed A in this local probe to start its real private computation."""
    def __init__(self, *args, pool, execute, **kwargs):
        super().__init__(*args, **kwargs)
        self.pool, self.execute = pool, execute
        self.computation = None

    def owner_read(self, *args, **kwargs):
        packet = super().owner_read(*args, **kwargs)
        if packet[0] == b"A":
            if self.computation is not None:
                raise ValueError("duplicate model admission")
            self.admission_ns = packet[1]
            self.computation = self.pool.submit(self.prepare_control)
        return packet

    def prepare_control(self):
        completed = self.execute("prepare", self.private_prompt)
        completed.check_returncode()
        record = completed.stdout
        if len(record) != 16 or record[:4] != b"V3A1":
            raise ValueError("malformed computed model record")
        with self.lock:
            self.record = record
            self.mark_prepared(time.monotonic_ns())
            self.commit()

    def check_computation(self, fixture, local_bit=1):
        if self.computation is None:
            raise ValueError("missing credentialed admission")
        self.computation.result()
        if type(local_bit) is not int or local_bit not in (0, 1):
            raise ValueError("invalid client receipt")
        bit = int(local_bit and self.events["prepared_ns"] < self.deadline)
        if self.events["prepared_ns"] < self.admission_ns:
            raise ValueError("model record predates credentialed admission")
        if self.authorized != bit or self.record != bytes.fromhex(fixture["record_hex"]):
            raise ValueError("different cutoff or private model record")
        # A record prepared before the deadline necessarily existed at the
        # later ticket sample. A late producer can finish on either side of it.
        if self.ready_record is not None and self.ready_record is not self.record:
            raise ValueError("different private cutoff snapshot")
        if self.events["prepared_ns"] < self.deadline and self.ready_record is None:
            raise ValueError("missing on-time private cutoff snapshot")
        if bit:
            opened = self.execute("open", self.ready_record)
            if not decoder_accepted(opened) or opened.stdout != bytes.fromhex(fixture["answer_hex"]):
                raise ValueError("different authorized private answer")
        return bit
