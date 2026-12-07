#!/usr/bin/env python3
"""Check the selected SHA-384 client's native memcpy and padding memset byte values."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STATIC = ROOT / "experiments/static-sha256"
sys.path.insert(0, str(STATIC))
import check_integration as integration

native = integration.native
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
LAYOUT = {
    "memcpy": {"symbol": "memcpy", "pc": "0x56c2f0", "bytes": 396,
               "sha256": "c0734e8f428146fcf55f78b9ec07ae4634db888898fd0239c1f5376907318b3c"},
    "memset": {"symbol": "memset", "pc": "0x56c480", "bytes": 260,
               "sha256": "2a52240d821daa128ae5807efe5c891560354e39f06b1b92d992e229112cbe49"},
}
THEOREMS = ("CANDIDATE_MEMCPY_BOUNDED_COPY", "CLIENT_MEMCPY_MEDIUM_VIEW", "CLIENT_MEMCPY_BOUNDED_COPY",
            "CLIENT_MEMSET_SMALL_ZERO", "CLIENT_MEMSET_MEDIUM_PREFIX", "CLIENT_MEMSET_MEDIUM_TAIL",
            "CLIENT_MEMSET_BOUNDED_ZERO")


def replay(artifact, tools, work, expected, fetch, timeout):
    integration.bind_code(artifact, work, expected, LAYOUT)
    sources = [HERE / "memory_entry.ml", HERE / "memcpy_value.ml", HERE / "memory_copy.ml",
               HERE / "memory_zero.ml", HERE / "memory_zero_medium.ml"]
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), *sources,
             Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
             Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
             Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json",
             work / "memcpy.bin", work / "memset.bin"]
    signatures = {str(path): native.sha(path) for path in files}
    result = integration.replay_kernel(tools, work, fetch, timeout, signatures, sources,
                                       THEOREMS, {"memcpy": "ZDR_CLIENT_MEMCPY", "memset": "ZDR_CLIENT_MEMSET"})
    if any(statement.count("ensures arm") != 1 for statement in result["theorems"].values()):
        raise ValueError("Expected one native machine judgment per libc theorem")
    result.update(elf_sha256=expected, layout=LAYOUT, maximum_copy_length=128, maximum_padding_clear_length=112,
                  destination_value_proved=True, zero_value_proved=True, sha384_digest_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-memory", CLIENT))
