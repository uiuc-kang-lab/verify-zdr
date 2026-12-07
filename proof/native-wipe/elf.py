#!/usr/bin/env python3
"""Extract real cleanup code from a static Linux AArch64 service ELF.

Selection and decoding are not a proof. The returned words are inputs to the
separate machine proof. Direct-call listings are diagnostic inventories, not a
proof of reachability, caller correctness, or complete control-flow coverage.
"""
import importlib.util
import hashlib
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parents[2]
_spec = importlib.util.spec_from_file_location("native_wipe_machine_inventory", ROOT / "proof/machine/check.py")
machine = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(machine)

# Accept only these complete Rust v0 paths. Crate disambiguators and backrefs
# vary between builds; path lengths, crates, modules, types and method do not.
PATTERNS = {
    "helper": re.compile(r"_RNvNt(?P<tee>Cs[0-9A-Za-z]+)_12confined_tee6memory11clear_bytes"),
    "noise_adapter": re.compile(
        r"_RNvXs[0-9A-Za-z]+_Nt(?P<tee>Cs[0-9A-Za-z]+)_12confined_tee5noise"
        r"NtB[0-9A-Za-z]+_10PrimitivesNtNt(?P<boundary>Cs[0-9A-Za-z]+)_17confined_boundary"
        r"8noise_nk10Primitives4wipe"),
}
HELPER_WORDS = [0xb40000a1, 0xf1000421, 0x3900001f, 0x91000400, 0x54ffffa1, 0xd65f03c0]
ADAPTER_PREFIX = [0xaa0103e0, 0xaa0203e1]

# This is a fixed compiler output selection, not an instruction semantics model.
# The separate HOL proof asserts the same complete caller bytes. Changed code or
# layout requires explicit proof review; it is never silently decoded as safe.
HMAC_PATTERN = re.compile(
    r"_RINvNt(?P<boundary>Cs[0-9A-Za-z]+)_17confined_boundary8noise_nk4hmac"
    r"NtNt(?P<tee>Cs[0-9A-Za-z]+)_12confined_tee5noise10Primitives"
    r"ECs[0-9A-Za-z]+_13nitro_service")
HMAC_WORDS = [
    0xd10303ff, 0xa90a7bfd, 0xa90b4ff4, 0x910283fd, 0x4f01e6c0, 0x4f02e781,
    0xaa0103f3, 0xad400c42, 0xaa0003f4, 0xd10083a8, 0x910003e1, 0xaa1303e0,
    0x52800802, 0xad0103e0, 0x6e201c44, 0x6e201c60, 0xad0307e1, 0x6e211c42,
    0x6e211c61, 0xad0003e4, 0xad0207e2, 0x9400dec7, 0x910103e1, 0xd10083a3,
    0xaa1403e8, 0xaa1303e0, 0x52800802, 0x52800404, 0x9400dec0, 0x910003e1,
    0xaa1303e0, 0x52800802, 0x9400df5c, 0x910103e1, 0xaa1303e0, 0x52800802,
    0x9400df58,
    # The digest's Zeroizing destructor was inlined as 32 volatile byte stores.
    *[0x381e03bf + 0x1000 * i for i in range(32)],
    0xa94b4ff4, 0xa94a7bfd, 0x910303ff, 0xd65f03c0,
]
HMAC_RELATIVE_OFFSETS = {"helper": 225704, "noise_adapter": 228848, "noise_hash": 228208}


# The Linux-host link moved all three callees together by 3556 bytes.
# Permit exactly the two observed layouts, including every relocated BL.
HMAC_LINUX_OFFSETS = {"helper": 229260, "noise_adapter": 232404, "noise_hash": 231764}
HMAC_CALLS = ((84, "noise_hash"), (112, "noise_hash"),
              (128, "noise_adapter"), (144, "noise_adapter"))


def _symbol_locations(data):
    """Include zero-size aliases omitted by the inventory helper.

    Run only after both existing ELF validators have checked the table bounds,
    string tables, section mappings and selected global function entries.
    """
    shoff = struct.unpack_from("<Q", data, 40)[0]
    shsize, shnum = struct.unpack_from("<HH", data, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize)
                for i in range(shnum)]
    rows = []
    for section in sections:
        _, kind, _, _, offset, size, link, _, _, _ = section
        if kind != 2:
            continue
        strings = sections[link]
        for pos in range(offset, offset + size, 24):
            nameidx, info, _, index, address, length = struct.unpack_from("<IBBHQQ", data, pos)
            if not index:
                continue
            start = strings[4] + nameidx
            end = data.index(b"\0", start, strings[4] + strings[5])
            rows.append({"symbol": data[start:end].decode("ascii"), "address": address,
                         "size": length, "section": index,
                         "alias_candidate": info & 15 == 2 or info >> 4 in (1, 2)})
    return rows


def _direct_calls(data, symbols, segments, selected):
    result = []
    targets = {entry["address"]: name for name, entry in selected.items()}
    for segment in segments:
        for offset in range(0, segment["file_bytes"] - 3, 4):
            word = struct.unpack_from("<I", data, segment["file_offset"] + offset)[0]
            if word & 0x7c000000 != 0x14000000:
                continue
            pc = segment["address"] + offset
            immediate = word & 0x03ffffff
            if immediate & 0x02000000:
                immediate -= 0x04000000
            target = pc + 4 * immediate
            if target not in targets:
                continue
            result.append({
                "address": pc, "word": word,
                "instruction": "BL" if word & 0x80000000 else "B",
                "target": targets[target], "target_address": target,
                "containing_functions": [entry["symbol"] for entry in symbols
                    if entry["address"] <= pc < entry["address"] + entry["size"]],
            })
    return result


def _sized_functions(data, selected, sizes):
    """Validate larger selected functions using the existing loader checks.

    The pilot validates all ELF headers, load mappings and symbol/string tables
    even with an empty selection. Its 64-byte leaf bound is intentionally not
    changed: this extension separately checks exact larger function sizes.
    """
    machine.pilot.elf_words(data, {})
    shoff = struct.unpack_from("<Q", data, 40)[0]
    shsize, shnum = struct.unpack_from("<HH", data, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize)
                for i in range(shnum)]
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phsize, phnum = struct.unpack_from("<HH", data, 54)
    mappings = [struct.unpack_from("<IIQQQQQQ", data, phoff + i * phsize)
                for i in range(phnum)]
    wanted = {entry["symbol"]: name for name, entry in selected.items()}
    metadata, words = {}, {}
    for section in sections:
        _, kind, _, _, offset, size, link, _, _, _ = section
        if kind != 2:
            continue
        strings = sections[link]
        for pos in range(offset, offset + size, 24):
            nameidx, info, other, index, address, length = struct.unpack_from("<IBBHQQ", data, pos)
            start = strings[4] + nameidx
            end = data.index(b"\0", start, strings[4] + strings[5])
            raw = data[start:end].decode("ascii")
            if raw not in wanted:
                continue
            name = wanted[raw]
            # The real monomorphized internal caller is STB_LOCAL/STT_FUNC;
            # the concrete exported hash implementation is STB_GLOBAL/STT_FUNC.
            binding = 0x02 if name == "hmac" else 0x12
            if info != binding or other != 0 or not 0 < index < shnum or name in metadata:
                raise ValueError("invalid/duplicate HMAC dependency function symbol")
            _, kind, flags, base, fileoff, size, _, _, _, _ = sections[index]
            if (kind != 1 or flags & 7 != 6 or length != sizes[name] or address % 4
                    or length % 4 or not base <= address < address + length <= base + size
                    or fileoff + size > len(data)):
                raise ValueError("invalid HMAC dependency code section/function bounds")
            matching = [m for m in mappings if m[0] == 1 and m[1] == 5
                        and m[3] <= base and base + size <= m[3] + m[5]
                        and fileoff == m[2] + base - m[3]]
            if len(matching) != 1:
                raise ValueError("HMAC dependency text does not match executable load mapping")
            offset = fileoff + address - base
            metadata[name] = {"symbol": raw, "address": address, "file_offset": offset,
                              "size": length, "section_index": index}
            words[name] = list(struct.unpack_from("<" + "I" * (length // 4), data, offset))
    if set(metadata) != set(selected):
        raise ValueError("missing HMAC dependency function")
    for entry in _symbol_locations(data):
        for name, target in metadata.items():
            if entry["symbol"] == target["symbol"] or not entry["alias_candidate"]:
                continue
            start, end = target["address"], target["address"] + target["size"]
            if (start <= entry["address"] < end or
                    entry["size"] and entry["address"] < end and start < entry["address"] + entry["size"]):
                raise ValueError(f"function alias/overlap for production {name}")
    return metadata, words


def extract_hmac(data):
    """Bind the full HMAC caller to cleanup code and an unproved hash callee.

    This preserves ``extract``'s existing schema. Only the 292 caller bytes are
    candidates for the separate conditional HOL theorem. Hash code is recorded
    for dependency identification, never certified by extraction or that proof.
    """
    cleanup = extract(data)
    data = bytes(data)
    try:
        inventory, _ = machine.symbols(data)
        callers = [entry for entry in inventory if HMAC_PATTERN.fullmatch(entry["symbol"])]
        if len(callers) != 1:
            raise ValueError("expected exactly one production HMAC symbol")
        adapter = cleanup["symbols"]["noise_adapter"]
        # Both methods must belong to precisely the same concrete trait impl.
        hash_name = adapter["symbol"][:-len("4wipe")] + "4hash"
        hashes = [entry for entry in inventory if entry["symbol"] == hash_name]
        if len(hashes) != 1:
            raise ValueError("expected exactly one production Noise hash symbol")
        hmac_match = HMAC_PATTERN.fullmatch(callers[0]["symbol"])
        adapter_match = PATTERNS["noise_adapter"].fullmatch(adapter["symbol"])
        if any(hmac_match[key] != adapter_match[key] for key in ("tee", "boundary")):
            raise ValueError("HMAC and cleanup functions belong to different crate instances")
        metadata, words = _sized_functions(data, {"hmac": callers[0], "noise_hash": hashes[0]},
                                          {"hmac": 292, "noise_hash": 164})
        caller = metadata["hmac"]
        targets = {**cleanup["symbols"], "noise_hash": metadata["noise_hash"]}
        offsets = {key: value["address"] - caller["address"] for key, value in targets.items()}
        if offsets not in (HMAC_RELATIVE_OFFSETS, HMAC_LINUX_OFFSETS):
            raise ValueError("unsupported production HMAC dependency layout")
        expected = HMAC_WORDS.copy()
        for offset, target in HMAC_CALLS:
            expected[offset // 4] = 0x94000000 | ((offsets[target] - offset) // 4)
        if words["hmac"] != expected:
            raise ValueError("unsupported production HMAC instructions")
        calls = []
        for offset, target in HMAC_CALLS:
            word = words["hmac"][offset // 4]
            if word & 0xfc000000 != 0x94000000:
                raise ValueError("HMAC expected a direct BL instruction")
            immediate = word & 0x03ffffff
            if immediate & 0x02000000:
                immediate -= 0x04000000
            address = caller["address"] + offset + 4 * immediate
            if address != targets[target]["address"]:
                raise ValueError("HMAC call target does not match selected dependency")
            calls.append({"offset": offset, "word": word, "target": target, "target_address": address})
        raw_hash = data[metadata["noise_hash"]["file_offset"]:
                        metadata["noise_hash"]["file_offset"] + metadata["noise_hash"]["size"]]
        return {"caller": caller, "words": words["hmac"],
                "hash_dependency": {"metadata": metadata["noise_hash"], "words": words["noise_hash"],
                                    "sha256": hashlib.sha256(raw_hash).hexdigest(), "proved": False},
                "relative_offsets": offsets, "calls": calls,
                "stack_layout": {"frame_bytes": 192, "inner": {"offset": 0, "size": 64},
                                 "outer": {"offset": 64, "size": 64},
                                 "digest": {"offset": 128, "size": 32},
                                 "saved_fp_lr": {"offset": 160, "size": 16},
                                 "saved_x20_x19": {"offset": 176, "size": 16}},
                "conditional_on_hash_contract": True, "decoder_is_not_a_proof": True}
    except (struct.error, UnicodeError, IndexError, KeyError, OverflowError) as error:
        raise ValueError("malformed HMAC ELF") from error


def extract(data):
    """Return ``symbols``, exact ``words`` and diagnostic ``direct_callers``.

    All selected symbols must be unique nonoverlapping global functions within
    the same file-backed executable mappings used by the ELF loader. Missing,
    renamed, duplicated, aliased or oversized selections fail closed.
    """
    if not isinstance(data, (bytes, bytearray)):
        raise ValueError("cleanup ELF input must be bytes")
    data = bytes(data)
    try:
        inventory, segments = machine.symbols(data)
        selected = {}
        for name, pattern in PATTERNS.items():
            matches = [entry for entry in inventory if pattern.fullmatch(entry["symbol"])]
            if len(matches) != 1:
                raise ValueError(f"expected exactly one production {name} symbol, got {len(matches)}")
            selected[name] = matches[0]
        metadata = {}
        words = machine.pilot.elf_words(data,
            {entry["symbol"]: name for name, entry in selected.items()}, metadata)
        if len({PATTERNS[name].fullmatch(entry["symbol"])["tee"]
                for name, entry in selected.items()}) != 1:
            raise ValueError("cleanup functions belong to different confined_tee crate instances")
        # A second function occupying any selected instruction bytes makes the
        # symbol-to-source association ambiguous, even when its name differs.
        rows = _symbol_locations(data)
        for target in metadata.values():
            if sum(entry["symbol"] == target["symbol"] for entry in rows) != 1:
                raise ValueError("duplicate production cleanup symbol")
        for entry in rows:
            for name, target in metadata.items():
                if entry["symbol"] == target["symbol"] or not entry["alias_candidate"]:
                    continue  # Duplicate selected names are rejected above.
                start, end = target["address"], target["address"] + target["size"]
                alias = start <= entry["address"] < end
                overlap = entry["size"] and entry["address"] < end and start < entry["address"] + entry["size"]
                if alias or overlap:
                    raise ValueError(f"function alias/overlap for production {name}")
        if words["helper"] != HELPER_WORDS:
            raise ValueError("unsupported production cleanup helper instructions")
        adapter = words["noise_adapter"]
        if len(adapter) != 3 or adapter[:2] != ADAPTER_PREFIX or adapter[2] & 0xfc000000 != 0x14000000:
            raise ValueError("unsupported production Noise cleanup adapter instructions")
        immediate = adapter[2] & 0x03ffffff
        if immediate & 0x02000000:
            immediate -= 0x04000000
        if metadata["noise_adapter"]["address"] + 8 + 4 * immediate != metadata["helper"]["address"]:
            raise ValueError("production Noise cleanup adapter branches to wrong helper")
        return {"symbols": metadata, "words": words,
                "direct_callers": _direct_calls(data, inventory, segments, metadata),
                "direct_callers_are_diagnostic_only": True}
    except (struct.error, UnicodeError, IndexError, KeyError, OverflowError) as error:
        raise ValueError("malformed cleanup ELF") from error


def _linked_data(data, address, size, flags, relro=False):
    """Read one file-backed static virtual range under the validated ELF mappings."""
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    headers = [struct.unpack_from("<IIQQQQQQ", data, phoff + i * stride) for i in range(count)]
    loads = [h for h in headers if h[0] == 1 and address < h[3] + h[6] and h[3] < address + size]
    if len(loads) != 1:
        raise ValueError("missing or ambiguous hash profile load mapping")
    _, perms, offset, base, _, filesz, _, _ = loads[0]
    if perms != flags or not base <= address < address + size <= base + filesz:
        raise ValueError("hash profile data outside expected file-backed mapping")
    start = offset + address - base
    if start + size > len(data):
        raise ValueError("truncated hash profile data")
    if relro and not any(h[0] == 0x6474e552 and h[3] <= address and
                         address + size <= h[3] + h[5] and start == h[2] + address - h[3]
                         for h in headers):
        raise ValueError("hash method table outside file-backed GNU_RELRO")
    return data[start:start + size]


def extract_hash_dispatch(data, hmac):
    """Bind the fixed Linux resolver profile to the actual method slots and code."""
    snow = "Cs1f98MnNkBTk_4snow"
    method = f"_RNvXs4_NtNt{snow}9resolvers7defaultNtB5_10HashSHA256NtNtB9_5types4Hash"
    profile = {
        "constructor": ("_RNvMs0_NtCsgmECuTA1ilh_12confined_tee5noiseNtB5_10Primitives3new", 0xb406d8, 800),
        "nsm": (f"_RNvXs4_NtCsiRVUgaM7GlU_14confined_nitro3nsmNtB5_11NsmResolverNtNt{snow}9resolvers14CryptoResolver12resolve_hash", 0xb12e70, 8),
        "resolver": (f"_RNvXNtNt{snow}9resolvers7defaultNtB2_15DefaultResolverNtB4_14CryptoResolver12resolve_hash", 0xb41264, 228),
        "reset": (method + "5reset", 0xb420c4, 36),
        "input": (method + "5input", 0xb41fe8, 220),
        "result": (method + "6result", 0xb420e8, 492),
        "alloc": ("_RNvCs5WqGp7zLRnA_7___rustc12___rust_alloc", 0xb0e334, 4),
    }
    selected = {key: {"symbol": entry[0]} for key, entry in profile.items()}
    metadata, words = _sized_functions(data, selected, {key: entry[2] for key, entry in profile.items()})
    if any(metadata[key]["address"] != entry[1] for key, entry in profile.items()):
        raise ValueError("unreviewed hash dispatch link layout")
    adapter = hmac["hash_dependency"]
    if adapter["metadata"]["address"] != 0xb40c54:
        raise ValueError("unreviewed native hash adapter layout")
    if _linked_data(data, 0x200dc0, 1, 4) != b"\x00":
        raise ValueError("constructor does not select the reviewed SHA256 tag")
    nsm_slot, = struct.unpack("<Q", _linked_data(data, 0xbab888, 8, 6, relro=True))
    if nsm_slot != metadata["nsm"]["address"]:
        raise ValueError("unexpected NsmResolver hash target")
    table_address = metadata["resolver"]["address"] + 444868
    table = struct.unpack("<9Q", _linked_data(data, table_address, 72, 6, relro=True))
    if table[1:3] != (112, 8) or table[6:] != tuple(metadata[k]["address"] for k in ("reset", "input", "result")):
        raise ValueError("unexpected SHA256 object layout or method targets")
    iv = struct.unpack("<8I", _linked_data(data, 0x202f10, 32, 4))
    if iv != (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
              0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19):
        raise ValueError("unexpected SHA256 reset IV")
    return {"symbols": metadata, "table_address": table_address, "table_prefix": list(table),
            "nsm_hash_slot": nsm_slot, "choice_byte_address": 0x200dc0,
            "reset_iv_address": 0x202f10, "reset_iv_words": list(iv),
            "words": {key: words[key] for key in ("constructor", "nsm", "resolver", "reset")}}
