"""Run original linked DER-profile and chain functions on the genuine archived document."""
import json
import hashlib
import struct
import subprocess


def replay(root, here, elf, clang, lld, qemu, temp, sha, historical):
    from check_primitive_vectors import build_linked_runner
    from response_loops import Slice

    sample = (root / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin").read_bytes()
    if len(sample) != 4396 or hashlib.sha256(sample).hexdigest() != historical["document_sha256"]:
        raise ValueError("different public AWS document")
    addresses = {"libc_start": (0x55fc70, 84), "original_profile": (0x5239ec, 1280),
                 "original_path": (0x389894, 1460)}
    static = Slice(elf.read_bytes(), 0x389894)
    labels = {name: {"pc": hex(pc), "bytes": size, "sha256": hashlib.sha256(static.static(pc,size,5)).hexdigest()}
              for name, (pc,size) in addresses.items()}
    symbols={"libc_start":"__libc_start_main","original_profile":"_RNvNtCsbSgeWSRvq5_17confined_boundary16attestation_path7profile",
             "original_path":json.loads((root/"proof/client-approval/layout.json").read_bytes())["path_verify"]["symbol"]}
    for name in labels:
        labels[name]["symbol"]=symbols[name]
    head = (root / "proof/client-p384/fixture.S").read_text().partition("run_case:\n")[0]
    runner = build_linked_runner(elf, temp, clang, lld, labels, head+(here/"sample.S").read_text(), sha(elf))
    not_before, not_after = historical["inclusive_path_window"]
    intervals = historical["cabundle_then_leaf_validity_seconds"]
    values = sorted({0, *(v+off for pair in intervals for v in pair for off in (-1, 0, 1)),
                     historical["timestamp_ms"]//1000, 2**63-1, 2**64-1})
    results = {}
    for cpu in ("cortex-a53","max"):
        accepted = rejected = 0
        rows = []
        for t in values:
            proc = subprocess.run([qemu,"-cpu",cpu,runner],input=sample+struct.pack("<Q",t),
                                  capture_output=True,timeout=30)
            if proc.returncode or len(proc.stdout)!=96 or proc.stderr:
                raise ValueError(f"original historical profile/path runner failed on {cpu} at {t}: {proc.returncode}, {proc.stderr!r}")
            words = struct.unpack("<12Q",proc.stdout)
            periods = [list(words[n:n+2]) for n in range(0,10,2)]
            if periods!=intervals:
                raise ValueError("archived DER dates decoded differently")
            yes = not_before <= t <= not_after
            if words[10:] != ((1,97) if yes else (0,4)):
                raise ValueError(f"wrong historical path decision at {t}: {words[10:]}")
            accepted += yes
            rejected += not yes
            rows.append([t,*words[10:]])
        results[cpu] = {"accepted_public_signing_key":accepted,"original_time_rejections":rejected,
                        "decisions":rows}
    return {"sample_sha256":historical["document_sha256"],"parsed_ca_and_leaf_intervals":intervals,
            "inclusive_path_window":[not_before,not_after],"evaluated_seconds_per_cpu":len(values),
            "cpus":results,"application_document_status":historical["service_document_result"]}
