"""Record a successful collector qualification inside the trusted observer."""
from check import SCHEMA, profile_digests, uint64


class Journal:
    def __init__(self, ingress, observer_log, address):
        if not uint64(address):
            raise ValueError("invalid enrolled address")
        self._ingress = ingress
        self._log = observer_log
        self._address = address
        self._prompt = None
        self._completion = None

    def poll_prompt(self):
        notice = self._ingress.poll_prompt()
        if notice is not None:
            if notice.address != self._address or self._prompt is not None:
                raise ValueError("duplicate or misaddressed prompt notice")
            self._prompt = {"event": "prompt", "address": notice.address,
                            "accepted": notice.accepted, "received_ns": self._log.elapsed_ns()}
        return notice

    def poll_completion(self):
        notice = self._ingress.poll_completion()
        if notice is not None:
            if (notice.address != self._address or self._completion is not None
                    or self._prompt is None or self._prompt["accepted"] is not True):
                raise ValueError("ineligible local completion")
            self._completion = {"event": "local_completion", "address": notice.address,
                                "received_ns": self._log.elapsed_ns()}
        return notice

    def completed_fixture(self, run):
        """Return the protected sidecar after the original socket archive is finalized."""
        if self._prompt is None or self._prompt["accepted"] is not True or self._completion is None:
            raise ValueError("missing successful fixture observations")
        return {
            "schema": SCHEMA,
            "platform": "linux-x86_64",
            "launch_id": run["launch_id"],
            "challenge": run["approval"]["offer_receipt"]["challenge"],
            "socket_returns_sha256": run["archive_sha256"]["socket-returns.json"],
            "profile_sha256": profile_digests(),
            "clock": "original-observer-monotonic-elapsed-ns",
            "address": self._address,
            "observations": [dict(self._prompt), dict(self._completion)],
        }
