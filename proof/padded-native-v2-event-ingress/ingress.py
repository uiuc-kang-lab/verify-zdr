"""Receive the pinned collector's addressed V2 notices on separate pipes."""
import fcntl
import os
from pathlib import Path
import re
import stat
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "padded-native-v2-event-source"))
from event_source import LocalCompletion, PromptNotice

MAX_FRAME = 512
ADDRESS = rb'(0|[1-9][0-9]{0,19})'
PROMPT = re.compile(rb'\{"address":' + ADDRESS + rb',"accepted":(true|false)\}\n')
COMPLETION = re.compile(rb'\{"address":' + ADDRESS + rb',"local_complete":true\}\n')


class NoticeProtocolError(ValueError):
    """Malformed or ineligible input on a trusted reader."""


def check_address(address):
    if type(address) is not int or not 0 <= address < 1 << 64:
        raise ValueError("invalid enrolled address")


def reader_identity(fd):
    metadata = os.fstat(fd)
    flags = fcntl.fcntl(fd, fcntl.F_GETFL)
    if (fd <= 2 or not stat.S_ISFIFO(metadata.st_mode)
            or os.readlink(f"/proc/self/fd/{fd}") != f"pipe:[{metadata.st_ino}]"
            or (flags & os.O_ACCMODE) != os.O_RDONLY or not flags & os.O_NONBLOCK):
        raise ValueError("notice ingress requires nonblocking anonymous pipe read ends")
    return metadata.st_dev, metadata.st_ino


class _Channel:
    def __init__(self, fd):
        self.fd = os.dup(fd)
        self.pending = bytearray()
        self.failed = False

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None
        self.pending.clear()

    def reject(self, reason):
        self.failed = True
        self.close()
        raise NoticeProtocolError(reason)

    def pull(self, limit):
        if self.failed:
            raise NoticeProtocolError("retired notice channel")
        if self.fd is None:
            return None
        end = self.pending.find(b"\n")
        if end < 0:
            try:
                part = os.read(self.fd, min(limit, MAX_FRAME - len(self.pending)))
            except (BlockingIOError, InterruptedError):
                return None
            if not part:
                if self.pending:
                    self.reject("truncated notice")
                self.close()
                return None
            self.pending.extend(part)
            end = self.pending.find(b"\n")
            if end < 0:
                if len(self.pending) == MAX_FRAME:
                    self.reject("oversized notice")
                return None
        line = bytes(self.pending[:end + 1])
        del self.pending[:end + 1]
        return line


class NoticeIngress:
    """Own the two reader duplicates for one trusted enrollment."""

    def __init__(self, address, prompt_reader, completion_reader):
        check_address(address)
        prompt = reader_identity(prompt_reader)
        completion = reader_identity(completion_reader)
        standard = {(entry.st_dev, entry.st_ino) for entry in (os.fstat(fd) for fd in (0, 1, 2))}
        if prompt == completion or prompt in standard or completion in standard:
            raise ValueError("prompt and completion readers must be distinct")
        self._prompt = _Channel(prompt_reader)
        try:
            self._completion = _Channel(completion_reader)
        except BaseException:
            self._prompt.close()
            raise
        self._address = address
        self._accepted = None
        self._completed = False
        self._stopped = False

    def _line(self, channel, grammar, limit):
        if type(limit) is not int or not 1 <= limit <= MAX_FRAME:
            raise ValueError("invalid notice read budget")
        line = channel.pull(limit)
        if line is None:
            return None
        match = grammar.fullmatch(line)
        if match is None or int(match[1]) != self._address:
            channel.reject("invalid or misaddressed notice")
        return match

    def poll_prompt(self, limit=MAX_FRAME):
        if self._stopped:
            return None
        match = self._line(self._prompt, PROMPT, limit)
        if match is None:
            return None
        if self._accepted is not None:
            self._prompt.reject("duplicate prompt notice")
        self._accepted = match[2] == b"true"
        return PromptNotice(self._address, self._accepted)

    def poll_completion(self, limit=MAX_FRAME):
        if self._stopped:
            return None
        # Separate pipes can be polled in either order. Keep completion
        # unread until the prompt record has been consumed or retired.
        if self._accepted is None and self._prompt.fd is not None:
            return None
        match = self._line(self._completion, COMPLETION, limit)
        if match is None:
            return None
        if self._accepted is not True:
            self._completion.reject("local completion without accepted prompt")
        if self._completed:
            self._completion.reject("duplicate local completion")
        self._completed = True
        return LocalCompletion(self._address)

    def stop(self):
        """Retire both channels, including any incomplete record."""
        self._stopped = True
        self._prompt.close()
        self._completion.close()


def open_session(address):
    """Return the trusted ingress and its collector's two blocking writers."""
    check_address(address)
    prompt_r, prompt_w = os.pipe()
    completion_r = completion_w = None
    try:
        completion_r, completion_w = os.pipe()
        os.set_blocking(prompt_r, False)
        os.set_blocking(completion_r, False)
        ingress = NoticeIngress(address, prompt_r, completion_r)
    except BaseException:
        os.close(prompt_w)
        if completion_w is not None:
            os.close(completion_w)
        raise
    finally:
        os.close(prompt_r)
        if completion_r is not None:
            os.close(completion_r)
    return ingress, prompt_w, completion_w
