"""Check the byte-cost bound for every token_model slice of the selected tokenizer."""
import hashlib
import json
from pathlib import Path
import struct


ROOT = Path(__file__).resolve().parents[2]
NATIVE_RECORD = "proof/model-decoder/text-decode-evidence.json"
NATIVE_SHA256 = "cbc45a410a60c3401a01377bfe35fc17a9f7c969ac5fcc5af86f9d356eacb61e"
TABLES = {
    "offsets.bin": "2458ea59d55269abd734d7db37ada3b38563c13796a62c8c9bfc752c7b864a03",
    "bytes.bin": "4e3242346035668c802100111e09ede417620d50a60fe016571e4c484b9dab58",
}
VOCABULARY = 151669
LIMIT = 144


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pinned(path, expected):
    data = (ROOT / path).read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, "unexpected SHA-256 for " + str(path))
    return data


def check_table():
    native = json.loads(pinned(NATIVE_RECORD, NATIVE_SHA256))
    model_inputs = {
        path: native["verification_inputs"][path]
        for path in ("src/tokenizer.rs", "src/tokenizer_tables.rs", "src/tokenizer_core.rs",
                     "proof/model-decoder/text_token_table.py")
    }
    for path, expected in model_inputs.items():
        pinned(path, expected)

    manifest_path = "models/tokenizer/manifest.json"
    manifest = json.loads(pinned(manifest_path, native["verification_inputs"][manifest_path]))
    reported = native["common_machine_results"]["tables"]
    tables = {}
    for name, expected in TABLES.items():
        require(reported[name]["sha256"] == manifest["files"][name] == expected,
                "inconsistent linked tokenizer table " + name)
        tables[name] = pinned(Path("models/tokenizer") / name, expected)
        require(len(tables[name]) == reported[name]["size"], "different table extent " + name)

    # word_value reads consecutive little-endian u32s. token_model accepts the
    # half-open slice between entries id and id+1 for each id below VOCABULARY.
    offsets = tables["offsets.bin"]
    payload = tables["bytes.bin"]
    require(len(offsets) == 4 * (VOCABULARY + 1), "incorrect number of token offsets")
    require(reported["checked_entries"] == VOCABULARY, "different native vocabulary size")
    bounds = struct.unpack(f"<{VOCABULARY + 1}I", offsets)
    require(bounds[0] == 0 and bounds[-1] == len(payload), "payload endpoints do not match")

    max_cost = 0
    max_count = 0
    witness = None
    nonascii_total = 0
    min_width = len(payload)
    max_width = 0
    for token in range(VOCABULARY):
        start, end = bounds[token], bounds[token + 1]
        require(start < end <= len(payload), "invalid token interval for ID " + str(token))
        width = end - start
        nonascii = sum(byte >= 128 for byte in payload[start:end])
        ascii_count = width - nonascii
        cost = ascii_count + 3 * nonascii
        require(cost <= LIMIT, "token exceeds the byte-cost budget at ID " + str(token))
        nonascii_total += nonascii
        min_width = min(min_width, width)
        max_width = max(max_width, width)
        if cost > max_cost:
            max_cost = cost
            max_count = 1
            witness = {"id": token, "start": start, "end": end,
                       "ascii_octets": ascii_count, "non_ascii_octets": nonascii}
        elif cost == max_cost:
            max_count += 1

    require([min_width, max_width] == reported["byte_lengths"], "different native token width range")
    return {
        "schema": "selected-tokenizer-byte-cost/v1",
        "table_sha256": TABLES.copy(),
        "native_text_decode_sha256": NATIVE_SHA256,
        "model_source_sha256": model_inputs,
        "service_elf_sha256": {name: image["elf_sha256"] for name, image in native["images"].items()},
        "checked_ids": VOCABULARY,
        "checked_octets": len(payload),
        "ascii_octets": len(payload) - nonascii_total,
        "non_ascii_octets": nonascii_total,
        "byte_width_range": [min_width, max_width],
        "maximum_cost": max_cost,
        "ids_attaining_maximum": max_count,
        "first_maximum_witness": witness,
        "cost_per_ascii_octet": 1,
        "cost_per_non_ascii_octet": 3,
        "budget": LIMIT,
    }


def singleton_lengths():
    """Independently decode the public vocabulary and reproduce the archived ARM64 stream."""
    archive = json.loads(pinned(NATIVE_RECORD, NATIVE_SHA256))["common_qemu_results"]["all_ids"]
    offsets = pinned("models/tokenizer/offsets.bin", TABLES["offsets.bin"])
    payload = pinned("models/tokenizer/bytes.bin", TABLES["bytes.bin"])
    bounds = struct.unpack(f"<{VOCABULARY + 1}I", offsets)
    lengths = {0}
    digest = hashlib.sha256()
    for token in range(archive["all_model_ids"]):
        record = bytearray([0xA5]) * 416
        value = b""
        if token >= VOCABULARY:
            record[:2] = bytes((1, 3))
        else:
            if not 151643 <= token < 151657:
                raw = payload[bounds[token]:bounds[token+1]]
                value = raw.decode("utf-8", errors="replace").encode("utf-8")
            lengths.add(len(value))
            record[0] = 0
            struct.pack_into("<Q", record, 8, len(value))
        record[24:408] = value + bytes(384-len(value))
        digest.update(record)
    require(digest.hexdigest() == archive["observation_sha256"], "different ARM64 all-ID transcript")
    return sorted(lengths), digest.hexdigest()


if __name__ == "__main__":
    print(json.dumps(check_table(), indent=2, sort_keys=True))
