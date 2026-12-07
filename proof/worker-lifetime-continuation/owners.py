"""Recover the concrete provider and its moved-from sentinel on the same native call."""
import hashlib
import json
from pathlib import Path
import sys
from types import FunctionType


def branch_owners(source, elf, role, work, part):
    sys.path.insert(0, str(source / "proof/model-decoder"))
    import check_service_transport_handoff as old
    h = old.handoff
    code, constants, prefix, _ = old.bind(elf, role, old.records(), work)
    captured = []
    observed_io = set()
    expected = [h.A("rng"), 0xBAC520, h.A("dh"), 0xBAE3E8, h.A("sha"), h.CIPHER, 0xBAE4F8]
    def check_owner(machine):
        actual = [machine.read(h.CHANNEL.plus(224 + j*8), 8) for j in range(7)]
        old.require(actual == expected and machine.read(h.W.plus(0x48),8) == 0,
                    "different provider object or live source at receipt decision")

    class Observed(h.Session):
        def __init__(self):
            super().__init__()
            captured.append(self)

        def external_return(self, target):
            if (target, self.value("x30")) in ((h.SEND,0xB05D2C),(h.RECEIVE,0xB05D70)):
                check_owner(self)
                observed_io.add(target)
            return super().external_return(target)

    run = FunctionType(h.trace.__code__, h.trace.__globals__ | {"Session": Observed},
                       h.trace.__name__, h.trace.__defaults__)
    cases = []
    for mode in old.MODES:
        if mode in ("auth_failure", "invalid_type"):
            continue  # response-sealed, decoder-retirement scope
        for outcome in old.RECEIPTS:
            captured.clear()
            row = run(code, constants, mode, outcome)
            old.require(row["owner_prefix"] == prefix and len(captured) == 1, "different owner")
            m = captured[0]
            check_owner(m)
            cases.append(mode + "/" + outcome)
    old.require(observed_io == {h.SEND,h.RECEIVE}, "missing actual frame transfer")
    return {"frame_entries": [hex(pc) for pc in sorted(observed_io)],
            "owner_and_sentinel_replays": len(cases), "cases_sha256":
            hashlib.sha256(json.dumps(cases).encode()).hexdigest(),
            "channel_offset": 0x570, "provider_offset": 224, "moved_from_zero": 0x48}
