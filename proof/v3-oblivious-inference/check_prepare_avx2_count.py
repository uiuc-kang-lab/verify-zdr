"""Price the enrolled prepare interval under the preceding AVX2 record delivery."""
import argparse
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
from types import SimpleNamespace

from check_auth_avx2 import Avx2, TARGETS, register_instruction, through_record
from check_auth_first_read import prepare
from check_complete_auth_entry import execute, enrolled_elf, extract
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_genuine_entry_copies import TUNING
from check_prepare_complete_count import PREPARE, READ_SP, bind_costs, check_nonlibc, layout, replay
from check_recipient_slot_count import substitute

MEMCPY = TARGETS[0xeacaf8][1]
MEMSET = TARGETS[0xeacb00][1]
TUNING_WORDS = dict.fromkeys((*TUNING, 0xeb3700, 0xeb8cd8), 4096)
NONLIBC = 12_430_470_217


def at_prepare(m, image, readable, writable):
    before, events, handoff = through_record(m, image, readable, writable)
    require(m.get("rip") == PREPARE and m.get("rsp")-80 == READ_SP and m.get("rcx") == READ_SP+0x190,
            "different live prepare frame")
    for addr, value in {**TUNING_WORDS, **{s: t for s, (_, t) in TARGETS.items()}}.items():
        require(m.fixed(m.mem(addr, 8)) == value, "different AVX2 libc state at prepare")
    return len(before)+len(handoff)


def leaf(raw, row):
    return replay(raw, row, memcpy=MEMCPY, memset=MEMSET, tuning=TUNING_WORDS,
                  instruction_model=register_instruction, return_pcs=True)


def check(path, kernel, table):
    image = Image(path)
    require(path.name == "nitro-framed-client" and sha256(image.data).hexdigest() == DIRECT_CLIENT,
            "different enrolled framed client")
    check_nonlibc(path, direct_framed=True)
    rows = layout(path)
    low, high = 0xdc3ad0, 0xdc8900
    raw = bytes(low)+image.load(low, high-low, 5)+bytes(15)
    traces = {row: leaf(raw, row) for row in dict.fromkeys(rows)}
    fees = [len(traces[row]) for row in rows]
    require(len(traces) == 11 and len(fees) == 800 and fees[9:792] == fees[9:12]*261,
            "different prepare schedule")
    bind_costs(fees, "prepare_avx2_cost.rs")
    require(sum(fees) == 33_616, "different AVX2 libc subtotal")
    total = NONLIBC+sum(fees)
    print(json.dumps({"first": fees[:9], "repeated": fees[9:12], "last": fees[792:],
                      "libc": sum(fees), "prepare": total}), flush=True)
    # Include actual argument tuples as well as ordered interior PCs.
    certificate = json.dumps(list(traces.items()), separators=(",", ":"))
    require(sha256(certificate.encode()).hexdigest() ==
            "6defd8ac8fd176ed00712058729f856da910be1cc5df892e47beb630a38a6bb8",
            "different prepare leaf PCs or public layout")
    from check_prepare_avx2_pcs import TABLE,render
    require(TABLE.read_text()==render(json.loads(certificate)),"different enrolled AVX2 libc PC table")
    if table:
        table.write_text(certificate+"\n")
    shuffled = fees.copy()
    shuffled[1], shuffled[2] = shuffled[2], shuffled[1]
    changed = substitute(image, 0xdc78b2, bytes.fromhex("60"), bytes.fromhex("40"))
    changed_raw = bytes(low)+changed.load(low, high-low, 5)+bytes(15)
    large = next(row for row in rows if row[2] == 3192)
    for control, reason in ((lambda: bind_costs(shuffled, "prepare_avx2_cost.rs"), "different ordered Verus libc fees"),
                            (lambda: leaf(changed_raw, large), "partial output or invalid libc return")):
        try:
            control()
        except ValueError as error:
            require(str(error) == reason, f"unexpected negative control rejection: {error}")
        else:
            raise ValueError("accepted a changed AVX2 prepare certificate")
    vdso = extract(enrolled_elf(kernel))
    for warm in (False, True):
        for matching in (False, True):
            tail = SimpleNamespace(prepare=partial(prepare, warm=warm, resolved_memset=MEMSET), extend=at_prepare)
            prefix, _, suffix = execute(image, vdso, 0, matching, Avx2(image, tail), register_instruction)
            require(len(prefix)+suffix == 3240+33*matching-int(warm),
                    "different live AVX2 application prefix")
            cumulative = len(prefix)+suffix+total
            print(json.dumps({"key_match": matching, "statx_warm": warm,
                              "from_authentication_through_prepare_ret": cumulative}), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("kernel", type=Path)
    cli.add_argument("--libc-pcs", type=Path)
    args = cli.parse_args()
    check(args.client, args.kernel, args.libc_pcs)
