"""Receive the public one-bit checkpoint message on a per-request datagram socket."""
from contextlib import ExitStack, contextmanager
from pathlib import Path
import errno
import json
import math
import os
import select
import socket
import stat
import tempfile
import threading
import time

from public_ticks import wait_until
from notification_receiver import KERNEL_NOTIFICATION_WAIT, TIMEVAL, PASS_PIDFD, enrolled_inode, readiness_byte, receive_packet, received_packet


DISPATCH_DELAY_NS = 100_000_000
PUBLICATION_DELAY_NS = 2_000_000
RECEIPT_POLL_NS = 2_000_000


class ReceiptPublication:
    """Publish one receipt and wake callers waiting for that same receipt."""
    def __init__(self, delay_ns=0):
        if type(delay_ns) is not int or delay_ns < 0:
            raise ValueError("invalid receipt publication delay")
        self.delay_ns = delay_ns
        self._condition = threading.Condition()
        self._message = None
        self._stage_timers = {}

    def publish(self, data, observed):
        self._install(data, observed)
        if self.delay_ns:
            wait_until(observed + self.delay_ns)

    def _install(self, data, observed):
        with self._condition:
            if self._message is not None:
                raise ValueError("duplicate receipt publication")
            for timer, floor in self._stage_timers.items():
                timer.arm(min(timer.target, max(floor, observed + self.delay_ns)))
            self._message = (data, observed)
            if not self.delay_ns:
                self._condition.notify_all()

    @contextmanager
    def stage_timer(self, timer, floor=0):
        # The same lock serializes late registration, installation and detach.
        # The timer becomes readable only at visibility or the capture deadline.
        with self._condition:
            if self._message is not None:
                timer.arm(min(timer.target, max(floor, self._message[1] + self.delay_ns)))
            self._stage_timers[timer] = floor
        try:
            yield
        finally:
            with self._condition:
                del self._stage_timers[timer]

    def _visible(self, now=None):
        return self._message is not None and (
            not self.delay_ns or (time.monotonic_ns() if now is None else now) >= self._message[1] + self.delay_ns
        )

    def sample_visible(self):
        # Installation is write-once. Take the clock sample after releasing
        # the lock so lock acquisition and release precede the deadline check.
        with self._condition:
            message = self._message
        checked = time.monotonic_ns()
        if message is None or (self.delay_ns and checked < message[1] + self.delay_ns):
            return None, checked
        return message, checked

    @property
    def message(self):
        with self._condition:
            return self._message if self._visible() else None

    def is_set(self):
        return self.message is not None

    def wait(self, timeout=None):
        if not self.delay_ns:
            with self._condition:
                return self._condition.wait_for(self._visible, timeout)
        start = time.monotonic_ns()
        deadline = None if timeout is None else start + max(0, math.ceil(timeout * 10**9))
        while True:
            with self._condition:
                now = time.monotonic_ns()
                if self._visible(now):
                    return True
            if deadline is not None and now >= deadline:
                return False
            next_probe = now + RECEIPT_POLL_NS - (now - start) % RECEIPT_POLL_NS
            target = next_probe if deadline is None else min(next_probe, deadline)
            wait_until(target)


class MeasuredReceiptPublication(ReceiptPublication):
    """Offline clock evidence from the real publication call in a measured session."""
    def _install(self, data, observed):
        before = time.monotonic_ns()
        super()._install(data, observed)
        self.bracket_ns = [before, time.monotonic_ns()]


@contextmanager
def private_notification(observer, path, *args, **kwargs):
    """Keep the live socket out of the capture volume in both candidate roles."""
    with tempfile.TemporaryDirectory(prefix="v3-notice-", dir="/tmp") as directory:
        private = Path(directory)
        identity = private.stat()
        if stat.S_IMODE(identity.st_mode) != 0o700 or identity.st_uid != os.geteuid():
            raise ValueError("unexpected notification directory ownership")
        with observer(path, *args, socket_path=private/"readiness.sock", **kwargs) as active:
            yield active


class CheckpointObserver:
    release_delay_ns = None

    def __init__(self, path, seconds, start_ns=None, *, socket_path=None):
        self.socket = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
        self.path = path
        self.socket_path = path if socket_path is None else socket_path
        self._endpoint_lock = threading.RLock()
        self._endpoint_closed = False
        self.client_pid = None
        self.sender_pid = None
        self.enrolled_inode = None
        self.sender_inode = None
        self._sender_exit_read_set = None
        self._wait_both_receipts = False
        self._kernel_notification_wait = False
        if self.release_delay_ns is not None:
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            self.socket.setsockopt(socket.SOL_SOCKET, PASS_PIDFD, 1)
        self.socket.bind(str(self.socket_path))
        self.socket.settimeout(seconds + 30)
        self.start_ns = time.monotonic_ns() if start_ns is None else start_ns
        self.deadline = self.start_ns + seconds * 10**9
        self.env = dict(os.environ, V3_CHECKPOINT_MONOTONIC_NS=str(self.deadline),
                        V3_CHECKPOINT_SOCKET=str(self.socket_path))
        self.public_received = ReceiptPublication()
        self.invalid_packet = False
        self.thread = threading.Thread(target=self.receive, daemon=True)

    @property
    def message(self):
        return self.public_received.message

    def enroll_client(self, pid):
        self._enroll_client(pid)

    def _enroll_client(self, pid, qualify=None):
        with self._endpoint_lock:
            if self._endpoint_closed or (self.release_delay_ns is not None and self.client_pid is not None):
                raise ValueError("notification endpoint cannot enroll another client")
            if self.release_delay_ns is not None:
                inode = enrolled_inode(pid)
                if qualify is not None:
                    qualify(pid, inode)
                st = os.fstat(self.socket.fileno())
                endpoint = dict(pid=pid,process_inode=inode,receiver=[st.st_dev,st.st_ino])
                if self.socket_path != self.path:
                    directory = self.socket_path.parent.stat()
                    node = self.socket_path.lstat()
                    if (self.socket.getsockname() != str(self.socket_path)
                            or directory.st_uid != node.st_uid or node.st_uid != os.geteuid()
                            or stat.S_IMODE(directory.st_mode) != 0o700 or not stat.S_ISSOCK(node.st_mode)):
                        raise ValueError("different private notification binding")
                    binding = dict(receiver=endpoint["receiver"], uid=node.st_uid,
                                   directory_mode=stat.S_IMODE(directory.st_mode),
                                   directory=[directory.st_dev, directory.st_ino],
                                   node=[node.st_dev, node.st_ino])
                    (self.path.parent/"notification-namespace.json").write_text(json.dumps(binding,indent=2)+"\n")
                self.record_reader()
                (self.path.parent/"notification-endpoint.json").write_text(json.dumps(endpoint,indent=2)+"\n")
                self.enrolled_inode = inode
            # The receiver can qualify a packet only after enrollment succeeds.
            self.client_pid = pid

    def record_reader(self):
        tid = self.thread.native_id
        if tid is None:
            return
        try:
            thread_fd = os.pidfd_open(tid,os.O_EXCL)
        except OSError as exc:
            if exc.errno in (errno.ESRCH,errno.EINVAL,errno.EPERM,errno.ENOSYS,errno.EACCES):
                return
            raise
        try:
            reader = dict(pid=os.getpid(),tid=tid,fd=self.socket.fileno(),
                          process_inode=enrolled_inode(os.getpid()),thread_inode=os.fstat(thread_fd).st_ino)
        finally:
            os.close(thread_fd)
        (self.path.parent/"notification-reader.json").write_text(json.dumps(reader,indent=2)+"\n")

    def validate_notification(self, data):
        """Profiles with a local latch can qualify the byte before publishing receipt."""

    def receive(self):
        self._receive()

    def _receive(self, sender_scope=None, on_zero=None, *, on_gate=None):
        sender_fd = None
        try:
            if self.release_delay_ns is None:
                data = self.socket.recv(2)
                observed = time.monotonic_ns()
            else:
                if sender_scope is None:
                    data, observed, pid, inode = receive_packet(self.socket)
                else:
                    data, observed, pid, sender_fd = sender_scope.enter_context(received_packet(self.socket))
                    inode = os.fstat(sender_fd).st_ino
                if (pid <= 0 or pid != self.client_pid or inode != self.enrolled_inode
                        or observed < self.deadline + self.release_delay_ns):
                    self.invalid_packet = True
                    return
                self.validate_notification(data)
                self.sender_pid = pid
                self.sender_inode = inode
            self.public_received.publish(data, observed)
            # Publication returns only after the configured visibility gate.
            if sender_fd is not None:
                # received_packet authenticated one readiness byte and the
                # sender pidfd is still owned by the enclosing ExitStack.
                if on_gate is not None:
                    on_gate(data, observed)
                if on_zero is not None and data == b"\0":
                    on_zero(observed)
                return sender_fd, bool(data[0])
        except ValueError:
            self.invalid_packet = True
        except OSError:
            pass

    def use_kernel_notification_wait(self):
        if self.thread.ident is not None or self._sender_exit_read_set is None:
            raise ValueError("kernel notification wait requires an unstarted gated read-set receiver")
        timeout = self.socket.gettimeout()
        if timeout is None or timeout <= 0 or not timeout.is_integer():
            raise ValueError("expected a whole-second notification timeout")
        # Set the kernel limit before switching off the Python poll wrapper.
        # SO_RCVTIMEO applies separately to each restarted blocking receive.
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.pack(int(timeout), 0))
        self.socket.setblocking(True)
        self._kernel_notification_wait = True

    def use_sender_exit_read_set(self, *, both_receipts=False):
        from sender_exit_readset import wait_for_sender_exit_read_set
        if self.release_delay_ns is None or not self.public_received.delay_ns:
            raise ValueError("sender exit read set requires a gated dispatcher")
        self._sender_exit_read_set = wait_for_sender_exit_read_set
        self._wait_both_receipts = both_receipts

    def receive_and_wait_for_sender_exit(self, on_zero=None, *, on_gate=None, on_exit=None):
        """Wait on the authenticated pidfd, then check status on the enrolled child."""
        with ExitStack() as sender_scope:
            receipt = self._receive(sender_scope, on_zero, on_gate=on_gate)
            if receipt is None:
                return False
            sender_fd, positive = receipt
            if not self._wait_both_receipts and not positive:
                return False
            wait = self._sender_exit_read_set or wait_for_sender_exit
            if not wait(sender_fd):
                return False
        succeeded = True if on_exit is None else on_exit()
        return positive & succeeded

    def __enter__(self):
        with self._endpoint_lock:
            if self._endpoint_closed:
                raise ValueError("notification endpoint is closed")
            self.thread.start()
            return self

    def result(self, expected):
        self.thread.join()
        if self.invalid_packet:
            raise ValueError("incorrect readiness disclosure")
        if self.message is None:
            raise ValueError("missing readiness disclosure")
        data, observed = self.message
        if not readiness_byte(data) or (expected is not None and data[0]!=expected) or observed < self.deadline:
            raise ValueError("incorrect readiness disclosure")
        self.socket.setblocking(False)
        try:
            self.socket.recv(1)
        except BlockingIOError:
            result = dict(start_ns=self.start_ns, deadline_ns=self.deadline,
                          observed_ns=observed, bit=data[0])
            if self.sender_pid is not None:
                result.update(sender_pid=self.sender_pid, sender_inode=self.sender_inode,
                              enrolled_inode=self.enrolled_inode)
            if self.public_received.delay_ns:
                result["publication_delay_ns"] = self.public_received.delay_ns
                result["publication_poll_ns"] = RECEIPT_POLL_NS
            if self._kernel_notification_wait:
                result["notification_wait"] = KERNEL_NOTIFICATION_WAIT
            if self._sender_exit_read_set is not None:
                from sender_exit_readset import PROFILE
                result["sender_exit_wait"] = PROFILE
                if self._wait_both_receipts:
                    result["sender_exit_receipts"] = "both"
            if isinstance(self.public_received, MeasuredReceiptPublication):
                result["publication_ns"] = self.public_received.bracket_ns
            return result
        raise ValueError("duplicate readiness disclosure")

    def __exit__(self, *_):
        with self._endpoint_lock:
            if not self._endpoint_closed:
                self.socket.close()
                self.socket_path.unlink(missing_ok=True)
                self._endpoint_closed = True


def wait_for_sender_exit(sender_fd):
    poller = select.poll()
    poller.register(sender_fd, select.POLLIN)
    events = poller.poll(250_000)
    return bool(events and events[0][1] & select.POLLIN)


class DispatcherObserver(CheckpointObserver):
    release_delay_ns = DISPATCH_DELAY_NS
    joined_child = None
    _joined_enrollment = False

    def enroll_client(self, pid):
        with self._endpoint_lock:
            if self._joined_enrollment:
                raise ValueError("joined dispatcher requires its child handle")
            super().enroll_client(pid)

    def enroll_joined_child(self, child):
        with self._endpoint_lock:
            if self._endpoint_closed or self.client_pid is not None:
                raise ValueError("joined dispatcher requires a fresh endpoint")
            self._joined_enrollment = True
            if child.returncode is not None:
                raise ValueError("joined dispatcher child already reaped")
            # Install the same Popen before its PID becomes eligible for receipt.
            self.joined_child = child
            try:
                super().enroll_client(child.pid)
            except BaseException:
                self.joined_child = None
                raise

    def __exit__(self, *args):
        with self._endpoint_lock:
            if self.joined_child is not None and self.thread.ident is not None:
                self.thread.join()
            self.joined_child = None
            super().__exit__(*args)

    def receive(self):
        if not self.public_received.delay_ns:
            return super().receive()
        self.receive_and_wait_for_sender_exit(on_exit=self.join_sender)

    def join_sender(self):
        return self.joined_child is None or self.joined_child.wait() == 0


class JoinedFrameObserver(DispatcherObserver):
    """Confirm the enrolled sender's status before releasing its decoded frame."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.sender_ready = threading.Event()
        self.sender_ok = False
        self.authorized = False

    def receive(self):
        try:
            self.authorized = self.receive_and_wait_for_sender_exit(on_exit=self.join_sender)
        finally:
            self.sender_ready.set()

    def join_sender(self):
        self.sender_ok = self.joined_child is not None and self.joined_child.wait() == 0
        return self.sender_ok

    def confirm_sender(self, bit, deadline, cancel):
        if not self.sender_ready.wait(max(0, deadline - time.monotonic())):
            raise TimeoutError("sender confirmation deadline expired")
        if cancel.is_set():
            return False
        if (time.monotonic() >= deadline or not self.sender_ok
                or self.authorized != (bit == bytes([1]))):
            raise ValueError("frame lacks a matching receipt and successful sender exit")
        return True


def grant_worker(fd,events):
    events["standby_signal_ns"]=time.monotonic_ns()
    if os.write(fd,b"\x01")!=1:
        raise ValueError("incomplete standby grant")
    events["standby_return_ns"]=time.monotonic_ns()


class RequestWake:
    """One relay signal after a complete request, with an optional protected continuation."""
    def __init__(self, after_wake=None, grant_fd=None):
        self.grant_fd=grant_fd
        self.public_grant=None
        self.after_wake=after_wake
        self.ready=threading.Event()
        self.events={}
        self.error=None
        self._grant_lock=threading.Lock()
        self._closed=False
        self.thread=threading.Thread(target=self.wait,daemon=True)

    def __enter__(self):
        with self._grant_lock:
            if self._closed or self.thread.ident is not None:
                raise ValueError("request wake can only start once")
            if self.grant_fd is not None:
                from public_grant import enrolled
                self.public_grant=enrolled()
            self.thread.start()
            return self

    def request_forwarded(self):
        with self._grant_lock:
            if self._closed or "request_forwarded_ns" in self.events:
                raise ValueError("closed or duplicate request forwarding")
            self.events["request_forwarded_ns"]=time.monotonic_ns()
            try:
                if self.public_grant is not None:
                    self.public_grant.run(self.grant_fd,self.events,grant_worker)
                elif self.grant_fd is not None:
                    grant_worker(self.grant_fd,self.events)
            except Exception as exc:
                self.error=exc
                raise
            finally:
                self.ready.set()

    def wait(self):
        self.ready.wait()
        if "request_forwarded_ns" in self.events and self.error is None:
            self.events["startup_wake_ns"]=time.monotonic_ns()
            try:
                if self.after_wake is not None:
                    self.after_wake()
            except Exception as exc:
                self.error=exc

    def result(self):
        if "request_forwarded_ns" not in self.events:
            raise ValueError("request wake was never signalled")
        self.thread.join()
        if self.error is not None:
            raise self.error
        return dict(self.events)

    def __exit__(self,*args):
        with self._grant_lock:
            first_exit = not self._closed
            self._closed = True
            self.grant_fd = None
            self.ready.set()
        if self.thread.ident is not None:
            self.thread.join()
        if (first_exit and "request_forwarded_ns" in self.events
                and self.public_grant is not None and self.public_grant.host):
            import json
            from pathlib import Path
            record=self.public_grant.record()
            record["request_ns"]=self.events["request_forwarded_ns"]
            Path("/result/session/public-grant.json").write_text(json.dumps(record,indent=2)+"\n")

def request_brackets(report,trace):
    from commit_observer import send_indices
    shared=report.get("checkpoint_clock_origin_ns")
    origin=report.get("request_trace_origin_ns",shared)
    start=report["readiness"]["start_ns"]
    if (type(origin) is not int or not 0<origin<=start or trace is None
            or (shared is not None and (origin!=start or "request_trace_origin_ns" in report))):
        raise ValueError("invalid request forwarding clock origin")
    last=send_indices(trace,"request")[1]
    brackets=trace["observer_monotonic_brackets_ns"]
    return origin+brackets[last][1],origin+brackets[last+1][0],origin+brackets[-1][0]
