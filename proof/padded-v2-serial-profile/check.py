"""Describe the first V2 serial qualification and its exact boundary inputs."""
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
FIXED = PROOF / "padded-v2-fixed-profile"
ARTIFACTS = (
    "proof/padded-v2-fixed-profile/evidence.json",
    "proof/padded-v2-serial-schedule/evidence.json",
    "tee/release/serial_v2_schedule.py",
    "tee/release/serial_v2_sockets.py",
    "proof/padded-native-upstream-relay-custody/guard.py",
    "proof/padded-native-vsock-peer-custody/peer.py",
    "proof/padded-native-v2-serial-capture/capture.py",
    "proof/padded-native-v2-serial-stop-projection/verify.py",
    "proof/padded-native-v2-serial-return-source/project.py",
    "proof/padded-native-v2-serial-qualification/qualify.py",
    "tee/nitro/src/bin/relay.rs",
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def select():
    selected = runpy.run_path(str(FIXED / "check.py"))["select"]()
    if selected != json.loads((FIXED / "evidence.json").read_bytes()):
        raise ValueError("fixed profile replay differs from the selected artifacts")
    sources = {name: (ROOT / name).read_bytes() for name in ARTIFACTS}
    relay = sources["tee/nitro/src/bin/relay.rs"]
    if b"thread::spawn" not in relay or relay.count(b"io::copy(") != 2:
        raise ValueError("archived relay behavior must be reassessed")
    serial = json.loads(sources["proof/padded-v2-serial-schedule/evidence.json"])
    if (serial["strict_flags"] != ["--no-cheating", "--compile"] or serial["verified"] <= 0
            or any(digest((ROOT / path).read_bytes()) != expected
                   for path, expected in serial["inputs_sha256"].items())):
        raise ValueError("the serial schedule source differs from its strict replay")
    return {
        "status": "serial_boundary_replay_requires_release_qualification",
        "architecture": selected["architecture"],
        "selected_fixed_profile": selected["artifacts"],
        "qualification_scope": {
            "enrolled_sessions_per_run": 1,
            "outstanding_boundary_operations": 1,
            "while_pending": ["inspect_same_invocation", "stop", "return_same_invocation"],
            "socket_ownership": "both_enrolled_legs_use_the_same_gate",
            "boundary_failure": "retire_session",
            "boundary_interruption": "retire_session",
            "earlier_observations": "retain_actual_visible_prefix",
            "internal_restarts": "accounted_for_in_native_observation_laws",
        },
        "archived_parent_relay_has_duplex_copy": True,
        "requires_exclusive_trusted_gate": True,
        "requires_independent_serial_witness": True,
        "inputs_sha256": {name: digest(data) for name, data in sources.items()},
    }


if __name__ == "__main__":
    print(json.dumps(select(), indent=2, sort_keys=True))
