#!/usr/bin/env python3
"""Replay the pinned Linux ARM64 client's SHA-384 routines and SHA-512 hardware compression."""
import json
from math import isqrt
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
import check_integration as integration

native = integration.native
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
LAYOUT = HERE / "layout.json"
THEOREMS = ("CLIENT_SHA384_INIT", "CLIENT_SHA384_FINAL_DELEGATE", "CLIENT_SHA384_OUTPUT",
            "CLIENT_SHA384_LENGTH_CALL", "CLIENT_SHA512_BLOCK_DISPATCH",
            "CLIENT_SHA384_UPDATE_EMPTY", "CLIENT_SHA384_UPDATE_LENGTH",
            "CLIENT_SHA384_PROVIDER_INIT_CALL", "CLIENT_SHA384_PROVIDER_FINAL_CALL",
            "CLIENT_SHA384_PROVIDER_FINAL_SHORT", "CLIENT_SHA384_PROVIDER_FINAL_RETURN",
            "CLIENT_SHA512_HW_ROUNDS", "CLIENT_SHA512_HW_COMPOSED_ROUNDS",
            "SHA512_HW_FEED_RETURN", "SHA512_HW_INPUT_ENTRY", "CLIENT_SHA512_HW_ONE_BLOCK",
            "SHA512_FIPS_ROUND_CONSTANTS", "CLIENT_SHA512_SCALAR_ROUNDS", "CLIENT_SHA512_SCALAR_LOOP",
            "SHA512_SCALAR_LOOP_CONSTANTS", "SHA512_SCALAR_MEMORY", "CLIENT_SHA512_SCALAR_FEED_RETURN",
            "CLIENT_SHA512_SCALAR_ENTRY", "CLIENT_SHA512_SCALAR_SPILLS", "CLIENT_SHA512_SCALAR_FEED_NEXT",
            "SHA512_SCALAR_ENTRY_SAVED", "SHA512_SCALAR_FEED_RESTORED",
            "CLIENT_SHA512_PAD_ENTRY", "CLIENT_SHA512_PAD_LONG_ZERO_CALL",
            "CLIENT_SHA512_PAD_FIRST_BLOCK_CALL", "CLIENT_SHA512_PAD_LAST_ZERO_CALL",
            "CLIENT_SHA512_PAD_SECOND_BLOCK", "CLIENT_SHA384_UPDATE_BULK_CALL",
            "CLIENT_SHA384_UPDATE_SMALL", "CLIENT_SHA384_UPDATE_REMAINDER",
            "CLIENT_SHA384_UPDATE_TAIL_COPY", "CLIENT_SHA384_UPDATE_PENDING_EMPTY",
            "CLIENT_SHA384_UPDATE_PENDING", "CLIENT_SHA384_UPDATE_PENDING_COPY",
            "CLIENT_SHA384_UPDATE_FILL_COPY", "CLIENT_SHA384_UPDATE_BUFFER_BLOCK",
            "CLIENT_SHA384_UPDATE_SHORT_COUNT", "CLIENT_SHA384_UPDATE_SET_USED",
            "CLIENT_SHA384_UPDATE_RETURN", "CLIENT_SHA384_UPDATE_AFTER_BUFFER",
            "CLIENT_SHA384_UPDATE_TAIL_TEST", "CLIENT_SHA384_UPDATE_LENGTH_BUFFER", "SHA512_SCALAR_PAIR_WORK",
            "CLIENT_SHA512_SCALAR_80_ROUNDS", "CLIENT_SHA512_SCALAR_ONE_BLOCK", "CLIENT_SHA512_PUBLIC_ONE_BLOCK")
VARIABLES = {"init": "ZDR_CLIENT_SHA384_INIT", "final": "ZDR_CLIENT_SHA384_FINAL",
             "sha512_final": "ZDR_CLIENT_SHA512_FINAL", "dispatcher": "ZDR_CLIENT_SHA512_DISPATCH",
             "update": "ZDR_CLIENT_SHA384_UPDATE", "provider_init": "ZDR_CLIENT_SHA384_PROVIDER_INIT",
             "provider_final": "ZDR_CLIENT_SHA384_PROVIDER_FINAL",
             "provider_running": "ZDR_CLIENT_SHA384_PROVIDER_RUNNING",
             "hardware": "ZDR_CLIENT_SHA512_HARDWARE", "constants": "ZDR_CLIENT_SHA512_CONSTANTS"}
# FIPS 180-4, section 5.3.4. The image stores each pair of words little-endian.
CONSTANTS = {
    0x2019f0: struct.pack("<QQ", 0xcbbb9d5dc1059ed8, 0x629a292a367cd507),
    0x201980: struct.pack("<QQ", 0x9159015a3070dd17, 0x152fecd8f70e5939),
    0x201430: struct.pack("<QQ", 0x67332667ffc00b31, 0x8eb44a8768581511),
    0x2011a0: struct.pack("<QQ", 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4),
    0x22dd68: struct.pack("<II", 0, 48),
}


def fips_round_constants():
    # FIPS 180-4 section 4.2.3 takes 64 fractional bits of the cube roots
    # of the first 80 primes. Use integer bounds so every bit is exact.
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % prime for prime in primes if prime <= isqrt(candidate)):
            primes.append(candidate)
        candidate += 1
    words = []
    for prime in primes:
        scaled = prime << 192
        lower, upper = 0, 1 << ((scaled.bit_length() + 2) // 3)
        while upper - lower > 1:
            middle = (upper + lower) // 2
            if middle**3 <= scaled:
                lower = middle
            else:
                upper = middle
        words.append(lower % (1 << 64))
    return struct.pack("<80Q", *words)


def check_provider(data, symbols, layout):
    address, size = 0x5cc260, 160
    provider = [(s["address"], s["size"]) for s in symbols if s["symbol"] == "ossl_sha384_functions"]
    if provider != [(address, size)]:
        raise ValueError("Wrong SHA-384 provider table")
    table = native.elf._linked_data(data, address, size, 6, relro=True)
    entries = list(struct.iter_unpack("<QQ", table))
    if entries[-1] != (0, 0) or any(key == 0 or ptr == 0 for key, ptr in entries[:-1]):
        raise ValueError("Invalid SHA-384 provider table terminator")
    methods = dict(entries[:-1])
    if len(methods) != len(entries) - 1:
        raise ValueError("Duplicate SHA-384 provider method")
    for key, name in ((2, "provider_init"), (3, "update"), (4, "provider_final")):
        if methods.get(key) != int(layout[name]["pc"], 16):
            raise ValueError(f"Wrong SHA-384 provider method {key}")
    return {str(key): hex(ptr) for key, ptr in entries[:-1]}


def bind(artifact, work, expected, layout):
    data = integration.bind_code(artifact, work, expected, layout)
    symbols = native.elf._symbol_locations(data)
    feature_symbols = [item for item in symbols if item["symbol"] == "OPENSSL_armcap_P"]
    if [(s["address"], s["size"]) for s in feature_symbols] != [(0x609528, 4)]:
        raise ValueError("Wrong OpenSSL ARM capability word")
    for address, value in CONSTANTS.items():
        if native.elf._linked_data(data, address, len(value), 4) != value:
            raise ValueError(f"Wrong read-only SHA-384 value at {address:#x}")
    constants = native.elf._linked_data(data, 0x2ff200, 640, 4)
    if constants != fips_round_constants():
        raise ValueError("Wrong SHA-512 compression round constants")
    if native.elf._linked_data(data, 0x2ff480, 8, 4) != bytes(8):
        raise ValueError("Wrong SHA-512 scalar round terminator")
    (work / "constants.bin").write_bytes(constants)
    return check_provider(data, symbols, layout)


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = json.loads(LAYOUT.read_text())
    proofs = [HERE / name for name in ("sha384.ml", "update.ml", "provider.ml", "hardware.ml",
                                      "compression.ml", "block.ml", "constants.ml", "scalar.ml", "scalar_exit.ml",
                                      "scalar_entry.ml", "scalar_spills.ml", "scalar_next.ml", "scalar_abi.ml",
                                      "padding.ml", "update_buffer.ml", "scalar_body.ml", "scalar_block.ml", "dispatch_block.ml")]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), LAYOUT, *proofs,
              Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
              Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    signatures = {str(path): native.sha(path) for path in inputs}
    provider = bind(artifact, work, expected, layout)
    signatures.update({str(path): native.sha(path) for path in work.glob("*.bin")})
    result = integration.replay_kernel(tools, work, fetch, timeout, signatures, proofs, THEOREMS, VARIABLES)
    for name, statement in result["theorems"].items():
        counts = {"CLIENT_SHA512_HW_ROUNDS": 40, "CLIENT_SHA512_SCALAR_ROUNDS": 32,
                  "CLIENT_SHA512_SCALAR_SPILLS": 21, "SHA512_FIPS_ROUND_CONSTANTS": 0,
                  "SHA512_SCALAR_LOOP_CONSTANTS": 0, "SHA512_SCALAR_MEMORY": 0, "SHA512_SCALAR_PAIR_WORK": 0}
        expected_judgments = counts.get(name, 1)
        if statement.count("ensures arm") != expected_judgments:
            raise ValueError(f"Unexpected native machine judgment count for {name}")
    result.update(elf_sha256=expected, layout=layout, provider_methods=provider,
                  readonly_constants={hex(addr): value.hex() for addr, value in CONSTANTS.items()},
                  hardware_one_block_compression_proved=True, scalar_one_block_compression_proved=True,
                  native_cpu_dispatch_proved=True, public_one_block_compression_proved=True,
                  provider_callback_bindings_checked=True,
                  streaming_digest_proved=False, multiblock_compression_proved=False,
                  scalar_compression_proved=False,
                  sha384_compression_proved=False, openssl_dispatch_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/client-sha384", CLIENT))
