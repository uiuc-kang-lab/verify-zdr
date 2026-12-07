"""Replay the ChaCha proofs and check their instruction fetches against the native client."""
import argparse
import json
from pathlib import Path
import re
import struct

import chacha_block as block
import chacha_bulk as bulk
import chacha_payload as payload
from native_poly1305 import Image, HERE, selected_client, sha


# Service and native client symbol entries. The last three calls are boundaries
# of the stream proof and have separate Poly1305 and detached-method proofs.
ENTRIES = {
    0x50620: 0x45c9f0, 0x50970: 0x45cd40, 0x528d0: 0x45fb50,
    0x52c40: 0x45ee30, 0x52da0: 0x45ef90, 0x53550: 0x45f740,
    0x53760: 0x45f950, 0x54c80: 0x460f10, 0x56ee0: 0x4637e0,
    0x53980: 0x45fc10, 0x54370: 0x460600,
}
CACHE = (0x9b2028, 0x5f5c04)


class ProofImage(bytes):
    """The Triton checkers request a 15-byte x86 decode window at each PC."""
    def __getitem__(self, index):
        if isinstance(index, slice) and index.start is not None and index.stop == index.start+15:
            self.fetched.add(index.start)
        return super().__getitem__(index)


def proof_fetches(service):
    raw = ProofImage(service.data)
    raw.fetched = set()
    block.check(raw)
    for opening in (True, False):
        block.key_route(raw, opening)
        payload.seek(raw, opening)
    changes = [bulk.rounds(raw, kernel) for kernel in bulk.KERNELS]
    bulk.prefix(raw)
    for same in (True, False):
        bulk.transform(raw, changes, 1, 0, same)
        for remainder in range(4):
            bulk.transform(raw, changes, 0, remainder, same)
    payload.capacity_guard(raw)
    payload.wrapper(raw, 32, 0)
    for remainder in range(64):
        payload.wrapper(raw, remainder)
    return raw.fetched


def rip_operand(row):
    pc, raw, asm = row
    match = re.fullmatch(r"(.+?)\s+# ([0-9a-f]+)(?: .*)?", asm)
    if not match or "rip" not in match[1]:
        raise ValueError(f"unrecognized RIP operand at {pc:x}")
    target = int(match[2], 16)
    displacement = struct.pack("<i", target-pc-len(raw))
    if raw.count(displacement) != 1:
        raise ValueError("ambiguous instruction displacement")
    return match[1], target, raw.replace(displacement, bytes(4))


def compare(service, client, fetched):
    remaining = set(fetched)
    constants = set()
    checked = 0
    symbolic_copy = {pc for pc in remaining if 0xa8023 <= pc < 0xa8055}
    remaining -= symbolic_copy
    if not symbolic_copy:
        raise ValueError("missing service memcpy path")
    for entry, dest in ENTRIES.items():
        size = service.sizes[entry]
        pcs = sorted(pc for pc in remaining if entry <= pc < entry+size)
        if not pcs:
            continue
        if client.sizes[dest] != size:
            raise ValueError("different symbol extent")
        left = {r[0]:r for r in service.code(entry, entry+size)}
        right = {r[0]:r for r in client.code(dest, dest+size)}
        for pc in pcs:
            row = left[pc]
            other = right[dest+pc-entry]
            _, raw, asm = row
            cq, actual, text = other
            if len(raw) != len(actual):
                raise ValueError("different instruction length")
            if "rip" in asm or "rip" in text:
                op, addr, masked = rip_operand(row)
                _, target, check = rip_operand(other)
                if addr == CACHE[0]:
                    if (client.relative.get(target) != CACHE[1] or raw[1]!=0x8d or actual[1]!=0x8b
                            or len(raw)!=7 or masked[:1]+masked[2:]!=check[:1]+check[2:]):
                        raise ValueError("different ChaCha CPU dispatch")
                elif raw[:2] == b"\xff\x15":
                    if masked != check:
                        raise ValueError("different indirect call operands")
                    callee = service.relative[addr]
                    if callee == 0xa8023:
                        if client.irelative.get(target) != 0x5040c0:
                            raise ValueError("different client memcpy resolver")
                    elif callee not in ENTRIES or client.relative.get(target) != ENTRIES[callee]:
                        raise ValueError("different indirect callee")
                else:
                    width = re.search(r"\b(YMMWORD|XMMWORD|QWORD|DWORD) PTR \[rip",op)
                    if not width or masked != check:
                        raise ValueError(f"different constant operand at {pc:x}")
                    n = {"YMMWORD":32, "XMMWORD":16, "QWORD":8, "DWORD":4}[width[1]]
                    if addr%n != target%n or service.load(addr,n,4) != client.load(target,n,4):
                        raise ValueError("different ChaCha constant")
                    constants.add((addr,target,n))
            elif raw[0] in (0xe8, 0xe9) and len(raw)==5:
                target = pc+5+int.from_bytes(raw[1:],"little",signed=True)
                mapped = dest+target-entry if entry<=target<entry+size else ENTRIES.get(target)
                if actual[0]!=raw[0] or cq+5+int.from_bytes(actual[1:],"little",signed=True)!=mapped:
                    raise ValueError("different direct call or jump")
            elif raw != actual:
                raise ValueError(f"different ChaCha instruction at {pc:x}/{cq:x}")
            remaining.remove(pc)
            checked += 1
    if remaining:
        raise ValueError(f"unmapped proof instruction: {min(remaining):x}")
    return dict(instructions=checked, read_only_constants=len(constants),
                memcpy_contract_instructions=len(symbolic_copy))


def main(service_path, client_path):
    digest = sha(service_path)
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    client_digest = selected_client(client_path)
    service, client = Image(service_path), Image(client_path)
    pcs = proof_fetches(service)
    result = compare(service,client,pcs)
    return dict(service_sha256=digest,client_sha256=client_digest,**result,
                checker_sha256=sha(Path(__file__)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("service_path",type=Path)
    p.add_argument("client_path",type=Path)
    print(json.dumps(main(**vars(p.parse_args())),indent=2))
