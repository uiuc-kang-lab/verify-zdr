"""Authenticate two diagnostic boots against the selected service's shutdown launch."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
CPU = HERE.parent / "cpu-witness"
sys.path.insert(0, str(CPU))
from verify import authenticated_report, ROOT, ROOT_CERT

IMAGE = "4cdc548ee46b6b84c85894c98113ab7aa50fd4a075616af90e4b36fb4ec0a6aa"
FIELDS = struct.Struct("<8s11i")


def check(image):
    hardware = HERE.parent / "shutdown-session/result.json"
    original, = json.loads(hardware.read_bytes())["running"]
    sources = [Path(__file__), HERE/"probe.c", hardware, ROOT_CERT, HERE.parent/"kernel-acpi-power-evidence.json",
               CPU/"capture.py", CPU/"verify.py", CPU/"build_image.py"]
    observations = []
    for name in ("boot-a", "boot-b"):
        record, response = HERE/(name+".json"), HERE/(name+".cbor")
        sources.extend((record, response))
        capture = json.loads(record.read_bytes())
        launch = capture["launch"]
        if (capture["other_launches_before"] or capture["launches_after"] or launch["State"] != "RUNNING"
                or launch["EnclaveID"] == original["EnclaveID"]):
            raise ValueError("unexpected diagnostic launch or cleanup")
        doc, _ = authenticated_report(image, capture, response.read_bytes(), IMAGE, original)
        (version, cap, size, boot, banners, states, missing, disabled, sysfs, tables,
         capability, parent) = FIELDS.unpack(doc["user_data"])
        if (version != b"PWRBOOT1" or not 0 < size < min(cap, 4 << 20) or boot != 1
                or (banners, states, missing, disabled) != (0, 0, 1, 1)
                or (sysfs, tables, capability, parent) != (0x62656572, -2, 1, 1)):
            raise ValueError("different signed guest boot observation")
        observations.append(dict(module_id=doc["module_id"], nonce=doc["nonce"].hex(), timestamp_ms=doc["timestamp"],
                                 log_capacity=cap, log_bytes=size, linux_version_lines=boot,
                                 missing_rsdp_lines=missing, interpreter_disabled_lines=disabled,
                                 sleep_support_banners=banners, sysfs_type=hex(sysfs), acpi_tables_stat=tables,
                                 effective_cap_sys_boot=capability, parent_pid=parent))
    if any(observations[0][key] == observations[1][key] for key in ("module_id", "nonce")):
        raise ValueError("repeated diagnostic launch or challenge")
    return dict(diagnostic_eif_sha256=IMAGE, service_bootstrap_pcr1=original["Measurements"]["PCR1"],
                service_launch=original["EnclaveID"], observations=observations,
                inputs_sha256={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()
                               for path in sources})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    print(json.dumps(check(cli.parse_args().image), indent=2, sort_keys=True))
