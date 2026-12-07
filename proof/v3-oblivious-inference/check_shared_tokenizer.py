"""Compare the private prompt preparation code in the two pinned x86 executables."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct

from check_contiguous_request import check_writer, check_receipt
from check_cache import instructions as native_instructions
from check_shared_preparation import admission
from check_shared_client import check_release_waits, check_role_selection
from check_sqrt import output
from check_trusted_mailbox_epoch import compare_real, prepared_fixture, frame_writer
from check_wipe import block
from mailbox_placement import check_pair as check_placement
from request_wait_sample import check as check_wait_sample
from request_send_sample import check as check_request_send
from compare_response_decoder import Image, digest
from trusted_mailbox_epoch import ALIGNED_CLIENT, ALIGNED_ENCODER, CONTIGUOUS_CLIENT, PROMPT_ENCODER, SHARED_CLIENT

TABLES = Path(__file__).resolve().parents[2] / "models/tokenizer"


class PromptImage(Image):
    def __init__(self, path, expected):
        super().__init__(path, expected)
        self.constants = {}
        self.used = set()
        base, size, offset = self.sections[".rodata"]
        rodata = self.raw[offset:offset + size]
        ends = []
        for filename, checksum in json.loads((TABLES / "manifest.json").read_text())["files"].items():
            data = (TABLES / filename).read_bytes()
            if digest(data) != checksum or rodata.count(data) != 1:
                raise ValueError(f"missing or ambiguous linked table {filename}")
            address = base + rodata.index(data)
            self.constants[address] = filename
            ends.append((address, address + len(data)))
        ordered = sorted(ends)
        if any(a[1] > b[0] for a, b in zip(ordered, ordered[1:])):
            raise ValueError("overlapping tokenizer tables")
        self.resolvers = {int(slot, 16): self.names[int(target, 16)] for slot, target in re.findall(
            r"^([0-9a-f]+)\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$",
            output("readelf", "-Wr", path), re.M)}

    def reference(self, op, target, name, site):
        if target in self.constants:
            if op != "lea":
                raise ValueError("unexpected table address operand")
            table = self.constants[target]
            self.used.add(table)
            return ("table", table)
        if target in self.resolvers:
            return ("indirect resolver", self.resolvers[target])
        if name.endswith("11format_chat") and op in ("movaps", "movups"):
            return ("template vector", self.data(".rodata", target, 16))
        if name.endswith("11format_chat") and op == "lea" and target not in self.slots:
            suffix = b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"
            if self.data(".rodata", target, len(suffix)) == suffix:
                return ("template", suffix)
        if target in self.slots and self.slots[target] not in self.names and op == "lea":
            raw, length, line, col = struct.unpack("<QQII", self.data(".data.rel.ro", target, 24))
            linked = self.slots[target]
            if raw not in (0, linked) or not 0 < length <= 1024:
                raise ValueError("invalid relocated panic location")
            return ("location", self.data(".rodata", linked, length), line, col)
        try:
            return super().reference(op, target, name, site)
        except ValueError as exc:
            raise ValueError(f"{name}+{site:#x} {op} {target:#x}") from exc


def check_entry(image, caller, root):
    code = native_instructions(image.path, caller, "t")
    calls = []
    for pc, (end, asm) in code.items():
        call = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if call and image.slots.get(end + int(call[1], 16)) == image.entries[root]:
            calls.append(pc)
    if len(calls) != 1:
        raise ValueError("expected one direct private preparation call")


def decomposition_searches(image, aligned):
    # Each probed key is fetched with four byte loads.
    name, = (n for n in image.functions if n.endswith("13single_record"))
    base = image.entries[name]
    code = native_instructions(image.path, name, image.functions[name])
    block(code, base + 0x71, """sub %r15,%r12
shr $1,%r12
add %r15,%r12
mov %r12,%rdx
imul %r8,%rdx
lea 0x0(,%rdx,4),%r10""")
    block(code, base + 0xad, """movzbl (%rdi,%r10,1),%r10d
movzbl (%rdi,%r11,1),%r11d
movzbl (%rdi,%rbx,1),%ebx
movzbl (%rdi,%r14,1),%ebp""")
    for offset, asm in ((0x92, "lea 0x1(%r10),%r11"), (0x9b, "lea 0x2(%r10),%rbx"),
                        (0xa4, "lea 0x3(%r10),%r14")):
        block(code, base + offset, asm)
    table, = (address for address, name in image.constants.items() if name == "decompositions.bin")
    normalize, = (n for n in image.functions if n.endswith("22verified_normalization9normalize"))
    root = image.entries[normalize]
    setup = native_instructions(image.path, normalize, image.functions[normalize])
    block(setup, root + 0x1a0, "mov $0xc120,%esi\nmov $0x6,%edx")
    if (image.references[normalize, 0x1aa] != table or
            image.slots[image.references[normalize, 0x1b4]] != base):
        raise ValueError("normalization search has different operands")
    block(code, base + 0xd3, f"cmp %ecx,%r11d\njb {base+0x60:x}\nja {base+0x69:x}")
    data = (TABLES / "decompositions.bin").read_bytes()
    block(code, base + 0x41, f"""mov %esi,%eax
xor %edx,%edx
div %r9d
mov %eax,%r9d
xor %eax,%eax
xor %r15d,%r15d
mov %r9,%r12
jmp {base+0x71:x}""")
    block(code, base + 0x60, f"""mov %r12,%r15
inc %r15
mov %r9,%r12
mov %r12,%r9
cmp %r12,%r15
jae {base+0xdf:x}""")
    block(code, base + 0xc0, """shl $0x18,%ebp
shl $0x10,%ebx
shl $0x8,%r11d
or %r10d,%r11d
or %ebx,%r11d
or %ebp,%r11d""")
    block(setup, root + 0x170, f"""add $0x2,%rsi
shl $0x6,%eax
or %edx,%eax
mov %eax,%r15d
mov %rsi,0x18(%rsp)
lea -0xac00(%r15),%eax
cmp $0x2ba4,%eax
jb {root+0x81:x}""")
    block(setup, root + 0x1b1, "mov %r15d,%ecx")

    def probes(char):
        lo, hi = 0, len(data) // 24
        rows = []
        while lo < hi:
            mid = (lo + hi) // 2
            rows.append(mid)
            key, = struct.unpack_from("<I", data, 24 * mid)
            if key == ord(char):
                return rows, True
            if key < ord(char):
                lo = mid + 1
            else:
                hi = mid
        return rows, False

    if aligned:
        # Equal UTF-8 width, unsuccessful searches, and equal probe counts.
        # Check pages relative to the aligned table, independent of load base.
        for char, expected in (("ß", [6, 3, 1] + [0] * 8), ("Ω", [6, 3, 1, 2] + [1] * 7)):
            rows, found = probes(char)
            pages = [24 * row // 4096 for row in rows]
            if found or pages != expected or len(char.encode()) != 2:
                raise ValueError("different bounded-input decomposition witness")
        classes = Counter()
        for cp in range(0x80, 0x800):
            rows, found = probes(chr(cp))
            if not found and len(rows) == 11:
                classes[tuple(24 * row // 4096 for row in rows)] += 1
        if sorted(classes.values()) != [3, 28, 35, 41, 295, 298, 338, 470]:
            raise ValueError("different page traces for two-byte normalization inputs")
    rows, _ = probes("<")
    return [row for row in rows if (table + 24 * row) % 64 > 60]


def check(client, helper, *, aligned=False, contiguous=False, z3=None):
    if contiguous:
        aligned = True
        pin = CONTIGUOUS_CLIENT
    else:
        pin = ALIGNED_CLIENT if aligned else SHARED_CLIENT
    genuine = PromptImage(client, pin)
    cover = PromptImage(helper, ALIGNED_ENCODER if aligned else PROMPT_ENCODER)
    check_role_selection(genuine, contiguous=contiguous)
    if contiguous:
        check_release_waits(genuine, (0x4314b9, 0x431422))
        check_writer(genuine, z3)
        check_receipt(genuine, z3)
    else:
        check_release_waits(genuine)
        writer = admission(genuine)
        if z3 is not None:
            frame_writer(genuine, z3, writer, 0x4308c6, 0x4308c7, (1081,))
    root, = (name for name in genuine.functions if name.endswith("9v3_prompt7prepare"))
    check_entry(genuine, "12nitro_client15genuine_request", root)
    check_entry(cover, "14mailbox_encode4main", root)
    pending = {root}
    verified = set()
    instructions = 0
    while pending:
        name = pending.pop()
        left = genuine.instructions(name)
        right = cover.instructions(name)
        if left != right:
            raise ValueError(f"different native preparation in {name}")
        verified.add(name)
        instructions += len(left)
        pending |= {n for n in genuine.edges | cover.edges if "18confined_inference" in n} - verified
    if genuine.used != set(genuine.constants.values()) or genuine.used != cover.used:
        raise ValueError("preparation graph did not reference every audited tokenizer table")
    if aligned and any(address % 4096 for image in (genuine, cover) for address in image.constants):
        raise ValueError("tokenizer table outside the required 4096-byte alignment")
    expected_crossings = [] if aligned else [128, 64, 32, 16, 8, 0]
    if decomposition_searches(genuine, aligned) != expected_crossings or decomposition_searches(cover, aligned):
        raise ValueError("different 64-byte boundary crossings for the template's first key")
    print(f"{len(verified)} native preparation functions, {instructions} instructions, "
          f"{len(genuine.used)} complete tokenizer tables matched")
    return pin


def accepted_pair(cover, real, verifier, shared_pin):
    launches = []
    for folder in (cover, real):
        report = json.loads((folder / "result.json").read_bytes())
        policy = json.loads((folder / "policy.json").read_bytes())
        launched = report["launch"]["EnclaveID"]
        instances = [entry for entry in report["running"] if entry["EnclaveID"] == launched]
        if len(instances) != 1:
            raise ValueError("missing unique running enclave for the capture")
        instance = instances[0]
        if (instance["Flags"] != "NONE" or instance["State"] != "RUNNING" or
                any(instance["Measurements"][key] != policy[key.lower()] for key in ("PCR0", "PCR1", "PCR2"))):
            raise ValueError("different service launch in the paired capture")
        launches.append(launched)
    if launches[0] == launches[1]:
        raise ValueError("expected separate enclave epochs")
    prepared_fixture(cover, verifier, shared=True, shared_pin=shared_pin, preloaded=True)
    compare_real(cover, real, verifier, require_shadow=True, shared=True, shared_pin=shared_pin,
                 require_confirmation=True, preloaded=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("helper", type=Path)
    parser.add_argument("--aligned-tables", action="store_true")
    parser.add_argument("--accepted-pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--contiguous-request", action="store_true", help="verify the aligned single-slice client")
    parser.add_argument("--z3", type=Path, help="verify both request paths through short TCP writes")
    parser.add_argument("--sampled-waits", action="store_true",
                        help="verify placed workers and live main-thread request waits in the aligned capture")
    args = parser.parse_args()
    if args.sampled_waits and args.contiguous_request:
        parser.error("the wait sampler is pinned to the split writer")
    if args.sampled_waits and not (args.aligned_tables and args.accepted_pair):
        parser.error("--sampled-waits requires an aligned accepted pair")
    pin = check(args.client, args.helper, aligned=args.aligned_tables, contiguous=args.contiguous_request, z3=args.z3)
    if args.accepted_pair:
        accepted_pair(*args.accepted_pair, pin)
        if args.contiguous_request:
            cover, genuine, _ = args.accepted_pair
            check_placement(cover, genuine, fixed_stack=True)
            print(json.dumps({role: check_request_send(folder, role)
                              for role, folder in (("cover", cover), ("genuine", genuine))}, indent=2))
    if args.sampled_waits:
        cover, genuine, _ = args.accepted_pair
        check_placement(cover, genuine, fixed_stack=True)
        print(json.dumps({role: check_wait_sample(folder, role)
                          for folder, role in ((cover, "cover"), (genuine, "genuine"))}, indent=2))
