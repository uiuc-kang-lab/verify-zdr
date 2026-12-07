"""Bind the entry predicate, both service profiles, and the actual ELF load overlay."""
import hashlib
import json
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
EXPERIMENT = Path("experiments/static-sha256")
PARENT = EXPERIMENT / "native-responder-constructor-evidence.json"
NAME = "CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE"
PROFILES = {
    "original": ("dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
                 "2d86906790623a987399e7ee7b9b50dcf0cc455bbe80d19e1fcd873038eee5fb"),
    "framed": ("d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded",
               "bc5501603489a5a48edd4fdd35f311cba4daddb3b575761260cb615e80343b3c"),
}
# Columns are the original HOL byte-list constant, the canonical bound image,
# virtual address, and imported length. The two libc constants use prefixes.
CODE = (
    ("candidate_build_responder_mc", "build_responder", 0xb080e0, 668),
    ("candidate_public_adapter_mc", "public_adapter", 0xb0ed6c, 312),
    ("candidate_snow_pubkey_mc", "snow_pubkey", 0xb41ce0, 12),
    ("candidate_snow_set_mc", "snow_set", 0xb41bd0, 256),
    ("candidate_memcpy_mc", "memcpy", 0xb8d220, 188),
    ("candidate_memset_mc", "memset", 0xb8d3b0, 128),
    ("candidate_hash_mc", "hash", 0xb0ec5c, 272),
    ("sha256_reset_mc", "reset", 0xb4282c, 36),
    ("sha_input_mc", "input", 0xb42750, 220),
    ("sha_result_mc", "result", 0xb42850, 492),
    ("candidate_compress_mc", "compress256", 0xb4787c, 7880),
    ("noise_writer_fixed_text", "writer_fixed_text", 0xb45384, 9464),
    ("noise_writer_fixed_choice", "writer_fixed_choice", 0x200510, 16),
    ("noise_writer_fixed_tables", "writer_fixed_tables", 0xad4fc0, 240),
    ("noise_writer_fixed_memcpy_tail", "writer_fixed_memcpy_tail", 0xb8d2dc, 208),
)
CONSTANTS = {
    (0xbae418, 8): 0xb41bd0, (0xbae428, 8): 0xb41ce0, (0x202d38, 32): 0,
    (0x200400, 16): 0x435f39313535325f4b4e5f6573696f4e,
    (0x2006a0, 16): 0x3635324148535f796c6f506168436168,
    (0x200600, 16): 0xffffffe8fffffff0fffffff800000000,
    (0x202d18, 16): 0xa54ff53a3c6ef372bb67ae856a09e667,
    (0x202d28, 16): 0x5be0cd191f83d9ab9b05688c510e527f,
}
SLOTS = ((0x200028, 8), (0x20003c, 4), (0xbabcd0, 4), (0xbabce8, 4), (0xbabd00, 4))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


class Image:
    def __init__(self, data):
        self.data = data
        require(data[:7] == b"\x7fELF\x02\x01\x01", "expected a little-endian ELF64")
        kind, machine, _, self.entry, phoff, shoff, _, _, phsize, phnum, shsize, shnum, _ = struct.unpack_from(
            "<HHIQQQIHHHHHH", data, 16)
        require((kind, machine, phsize, shsize) == (2, 183, 56, 64), "static AArch64 ET_EXEC layout")
        self.ph = [struct.unpack_from("<II6Q", data, phoff + i * phsize) for i in range(phnum)]
        require(not any(p[0] in (2, 3) for p in self.ph), "runtime interpreter or dynamic relocation")
        for i in range(shnum):
            _, typ, flags = struct.unpack_from("<IIQ", data, shoff + i * shsize)
            require(not (flags & 2 and typ in (4, 9, 19)), "allocated relocation section")
        self.loads = [(v, filesz, memsz, fl, off) for typ, fl, off, v, _, filesz, memsz, _ in self.ph if typ == 1]
        require(len(self.loads) == 4 and all(f <= m and o + f <= len(data) for v, f, m, fl, o in self.loads),
                "invalid load segment")
        require(all(a + m <= b for (a, _, m, _, _), (b, *_) in zip(self.loads, self.loads[1:])),
                "overlapping loads or unsorted addresses")

    def at(self, a, n):
        rows = [self.data[o + a-v:o + a-v+n] for v, f, _, _, o in self.loads if v <= a and a+n <= v+f]
        require(len(rows) == 1, f"file-backed address {a:#x}/{n}")
        return rows[0]

    def signature(self):
        return [[hex(v), f, m, fl, sha(self.at(v, f) + bytes(m-f))] for v, f, m, fl, _ in self.loads]


def overlay(original, other):
    require(original.ph == other.ph and original.entry == other.entry, "differing program headers or entry")
    # Compare the entire mapped state, including zero-fill. The five replacements
    # use the destination image's actual bytes and the same guest virtual address.
    changed = []
    for v, f, m, _, _ in original.loads:
        before = original.at(v, f) + bytes(m-f)
        wanted = other.at(v, f) + bytes(m-f)
        replaced = bytearray(before)
        for a, n in SLOTS:
            if v <= a and a+n <= v+f:
                replaced[a-v:a-v+n] = other.at(a,n)
        require(replaced == wanted, f"load change outside five slots in {v:#x}")
        changed.extend(hex(v+i) for i,(a,b) in enumerate(zip(before,wanted)) if a != b)
    return changed


def bind(img, parent):
    result, data = {}, {}
    for name, stem, a, n in CODE:
        whole = {"memcpy":396,"memset":260}.get(stem, n)
        raw = img.at(a, whole)
        require(sha(raw) == parent["bound_images"][f"images115/{stem}.bin"], f"HOL import {name}")
        data[name] = raw[:n]
        result[name] = [hex(a), n, sha(data[name])]
    for (a,n),value in CONSTANTS.items():
        require(int.from_bytes(img.at(a,n), "little") == value, f"required constant {a:#x}")
    return result, data


def location_rows(img):
    result=[]
    for address,_ in SLOTS[2:]:
        p,n,line,column=struct.unpack("<QQII",img.at(address-16,24))
        require(n==23 and img.at(p,n)==b"boundary/src/effects.rs","Rust panic source path")
        result.append({"line_address":hex(address),"file":"boundary/src/effects.rs",
                       "path_address":hex(p),"line":line,"column":column})
    return result


def digest_json(value):
    return sha(json.dumps(value,sort_keys=True,separators=(",",":")).encode())


def inspect(paths, source, work):
    parent_bytes = (source/PARENT).read_bytes()
    parent = json.loads(parent_bytes)
    term = (HERE/"constructor.term").read_text()
    require(sha(" ".join(term.split()).encode()) == parent["statement_sha256"][NAME], "parent theorem digest")
    images = {}
    rows = {}
    for profile, pair in zip(PROFILES, (paths[:2],paths[2:]), strict=True):
        rows[profile] = {}
        for kind, path, expected in zip(("release","stripped"),pair,PROFILES[profile],strict=True):
            raw=Path(path).read_bytes()
            require(sha(raw) == expected, f"wrong {profile} {kind} ELF")
            img=Image(raw)
            bound,data=bind(img,parent)
            images[profile,kind] = img
            if (profile,kind)==("framed","release"):
                for name, content in data.items():
                    (work/(name+".bin")).write_bytes(content)
            rows[profile][kind] = dict(sha256=expected, loads=img.signature(),
                                       constructor_fixed_binding_sha256=digest_json({
                                           "images":bound,"constants":[[hex(a),n,hex(v)] for
                                                                      (a,n),v in sorted(CONSTANTS.items())]}),
                                       elf_section_header_offset=int.from_bytes(img.at(0x200028,8),"little"),
                                       panic_locations=location_rows(img),
                                       overlay_values=[int.from_bytes(img.at(a,n),"little") for a,n in SLOTS])
    for (profile,kind),img in images.items():
        expected_lines=(255,224,213) if profile=="original" else (321,290,279)
        require([(r["line"],r["column"]) for r in location_rows(img)]==list(zip(expected_lines,(59,81,50))),
                f"{profile} {kind} diagnostic source coordinates")
    baseline=images["original","release"]
    for key,img in images.items():
        rows[key[0]][key[1]]["changed_addresses_from_original_release"] = overlay(baseline,img)
    stripped_diff=overlay(images["original","stripped"],images["framed","stripped"])
    require(len(stripped_diff)==6 and len(overlay(baseline,images["framed","release"]))==7,
            "unexpected profile differences")
    return rows,bound,stripped_diff,baseline,parent
