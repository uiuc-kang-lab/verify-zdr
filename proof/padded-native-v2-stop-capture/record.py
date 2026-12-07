"""Capture one reached stop using the original socket-log clock."""
import json
from verify import SCHEMA, profile, sha, tcp, uint64


class Log(tcp.Log):
    """Retain the byte slices already committed by the original socket log."""

    def __init__(self):
        super().__init__()
        self.parts = []
        self.stopped = False

    def returned(self, leg, method, demand, part, before_ns, after_ns):
        if self.stopped:
            raise ValueError("socket log is retired")
        super().returned(leg, method, demand, part, before_ns, after_ns)
        self.parts.append(bytes(part).hex())


class Recorder:
    def __init__(self, ingress, log, address):
        if not uint64(address):
            raise ValueError("invalid enrolled address")
        self._ingress = ingress
        self._log = log
        self._address = address
        self._prompt = None
        self._completion = None

    def poll_prompt(self, limit=512):
        if self._log.stopped:
            return None
        notice = self._ingress.poll_prompt(limit)
        if notice is not None:
            if notice.address != self._address or self._prompt is not None:
                raise ValueError("unexpected prompt ingress")
            self._prompt = {"event": "prompt", "address": self._address, "accepted": notice.accepted,
                            "received_ns": self._log.elapsed_ns()}
        return notice

    def poll_completion(self, limit=512):
        if self._log.stopped:
            return None
        notice = self._ingress.poll_completion(limit)
        if notice is not None:
            if (notice.address != self._address or self._completion is not None
                    or self._prompt is None or self._prompt["accepted"] is not True):
                raise ValueError("unexpected local completion ingress")
            self._completion = {"event": "local_completion", "address": self._address,
                                "received_ns": self._log.elapsed_ns()}
        return notice

    def stop(self, launch_id, challenge=None, pending_call=None):
        """Sample the stop and retire the readers without a final drain."""
        if self._log.stopped:
            raise ValueError("the original stop is already recorded")
        stop_ns = self._log.elapsed_ns()
        self._log.stopped = True
        self._ingress.stop()
        socket_bytes = (json.dumps(self._log.archive(), indent=2) + "\n").encode()
        return socket_bytes, {
            "schema": SCHEMA,
            "platform": "linux-x86_64",
            "clock": "original-observer-monotonic-elapsed-ns",
            "address": self._address,
            "launch_id": launch_id,
            "challenge": challenge,
            "socket_returns_sha256": sha(socket_bytes),
            "profile_sha256": profile(),
            "returned_parts": list(self._log.parts),
            "pending_call": None if pending_call is None else dict(pending_call),
            "stop_ns": stop_ns,
            "observations": [dict(row) for row in (self._prompt, self._completion) if row is not None],
        }
