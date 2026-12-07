"""Qualify the returned Noise public key of the selected revised ARM64 client."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STATIC = ROOT / "experiments/static-sha256"
PUBLIC = ROOT / "proof/public-key-sampling"
spec = importlib.util.spec_from_file_location("revised_rng", ROOT / "proof/v2-client-entropy/check.py")
rng = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rng)
sys.path.insert(0, str(PUBLIC))
from check_fixed_base_vectors import ALPHABET, OFFSET, indices, build_linked_runner

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def reference(seed):
    return X25519PrivateKey.from_private_bytes(seed).public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)

def layout_and_table(stock, revised, work):
    archived = json.loads((STATIC / "client-edwards-layout.json").read_bytes())
    a, b = stock.read_bytes(), revised.read_bytes()
    require(sha(a) == rng.STOCK and sha(b) == rng.REVISED, "unknown client ELF")
    layout = {}
    elf = rng.rng.integration.native.elf
    rng.rng.integration.bind_code(stock, work, rng.STOCK, archived)
    syms = rng.names(revised)
    for name, old in archived.items():
        pc, n = syms[old["symbol"]]
        require(n == old["bytes"], name + " length")
        pc0 = int(old["pc"], 16)
        original, new = elf._linked_data(a, pc0, n, 5), elf._linked_data(b, pc, n, 5)
        if name == "client_edwards_table":
            off = 0x4c8
            for base, raw, dest in [(pc0, original, int(archived["client_memcpy"]["pc"], 16)),
                                    (pc, new, syms["memcpy"][0])]:
                rng.rng.bl((base, raw), base + off, dest)
            require(original[:off] == new[:off] and original[off+4:] == new[off+4:], "table outside call")
        else:
            require(original == new, name + " machine code")
        layout[name] = dict(old, pc=hex(pc), sha256=sha(new))

    functions = {"client_public":"10Primitives6public", "dh_set":"2Dh3set",
                 "dh_get":"2Dh6pubkey", "dh_resolver":"10resolve_dh"}
    images = {}
    for name, suffix in functions.items():
        symbol, = [k for k in syms if k.endswith(suffix)]
        pc, n = syms[symbol]
        raw = elf._linked_data(b, pc, n, 5)
        images[name] = (pc,raw)
        layout[name] = {"symbol":symbol,"pc":hex(pc),"bytes":n,"sha256":sha(raw)}
    resolver = images["dh_resolver"]
    addr = rng.rng.adr(resolver, resolver[0]+0x3c, 1)
    table = rng.table(b, addr, 9)
    require(table[1:3] == (64,1) and table[6] == images["dh_set"][0] and
            table[8] == images["dh_get"][0], "resolver DH size or vtable slots")
    setter, getter = images["dh_set"], images["dh_get"]
    rng.rng.bl(setter, setter[0]+0xcc, int(layout["client_mul_base_clamped"]["pc"],16))
    require(struct.unpack("<3I", getter[1]) == (0x91008000,0x52800401,0xd65f03c0),
            "getter must return object+32 and length 32")
    # Compare the complete successful return path to each archived HOL input.
    # Bytes after each listed RET are a cold length-error tail.
    curve = json.loads((STATIC / "client-curve-call-layout.json").read_bytes())
    writer = json.loads((STATIC / "client-writer-layout.json").read_bytes())
    old_methods = {"client_public":curve["client_public_adapter"], "dh_set":writer["client_snow_set"],
                   "dh_get":writer["client_snow_pubkey"]}
    rng.rng.integration.bind_code(stock, work, rng.STOCK, old_methods)
    for name, success_bytes in [("client_public",0x120),("dh_set",0xe8),("dh_get",12)]:
        pc, raw = images[name]
        old = old_methods[name]
        require(pc == int(old["pc"],16) and len(raw) == old["bytes"], "changed method layout")
        original = elf._linked_data(a,pc,len(raw),5)
        require(raw[success_bytes-4:success_bytes] == bytes.fromhex("c0035fd6"), "wrong return cut")
        if name == "dh_set":
            for body, dest in [(original,int(archived["client_memcpy"]["pc"],16)), (raw,syms["memcpy"][0])]:
                rng.rng.bl((pc,body),pc+0x28,dest)
            original = original[:0x28] + raw[0x28:0x2c] + original[0x2c:]
        require(original[:success_bytes] == raw[:success_bytes], "changed " + name + " success path")
    require(elf._linked_data(b,0x22e340,32,4)==bytes(32), "reset operand must be zero")
    return layout, addr

def inspect(native, seeds):
    require(len(native) == 128*len(seeds), "short/extra wrapper output")
    reset = bytes(32) + reference(bytes(32))
    keys = []
    for i, seed in enumerate(seeds):
        record = native[128*i:128*(i+1)]
        key = record[16:48]
        require(record[:16] == record[48:64] == bytes([0xa5])*16, "return slot bounds")
        require(key == reference(seed), "public key does not match the input scalar")
        require(record[64:] == reset, "DH object reset")
        keys.append(key)
    return keys

def verify(args):
    idx = indices()
    canonical = [(8*(ALPHABET+i)).to_bytes(32,"little") for i in idx]
    # All preimages of one nontrivial clamped input, varying only the five discarded bits.
    seed = canonical[-2]
    aliases = [bytes([seed[0] | lo])+seed[1:31]+bytes([(seed[31] & 63) | (hi<<6)])
               for hi in range(4) for lo in range(8)]
    seeds = canonical + aliases
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        layout, addr = layout_and_table(args.stock, args.revised, work)
        source = f".equ selected_vtable, {addr:#x}\n" + (HERE/"public.S").read_text()
        runner = build_linked_runner(args.revised, work, args.clang, args.lld, layout, source, rng.REVISED)
        native = subprocess.run([args.qemu,runner], input=b"".join(seeds), capture_output=True,
                                check=True, timeout=60).stdout
    keys = inspect(native,seeds)
    require(len(set(keys[len(canonical):])) == 1, "clamp aliases")
    pairs = 0
    for i, ix in enumerate(idx):
        for j, jx in enumerate(idx):
            require((keys[i]==keys[j]) == (ix==jx or ix+jx==OFFSET), "public sign quotient fixture")
            pairs += ix != jx and keys[i] == keys[j]
    controls = []
    for offset, label in [(16,"wrong returned key"),(48,"overflow into trailing sentinel"),(64,"wrong reset")]:
        changed = bytearray(native)
        changed[offset] ^= 1
        try:
            inspect(changed,seeds)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError("accepted " + label)
    inputs = [HERE/"check.py", HERE/"public.S", STATIC/"client-edwards-layout.json",
              STATIC/"check_primitive_vectors.py",STATIC/"check_integration.py",
              STATIC/"client-curve-call-layout.json",STATIC/"client-writer-layout.json",
              STATIC/"client-curve-calls-evidence.json",
              PUBLIC/"check_fixed_base_vectors.py",ROOT/"proof/v2-client-entropy/check.py",
              ROOT/"proof/v2-client-entropy/evidence.json",ROOT/"tee/src/noise.rs"]
    return {"stock_elf_sha256":rng.STOCK,"revised_elf_sha256":rng.REVISED,"resolver_vtable":hex(addr),
            "layout":layout,"table_call_relocation":{"offset":"0x4c8","target":"memcpy"},
            "clamped_indices":len(idx),"ordered_index_pairs":len(idx)**2,"distinct_reflected_pairs":pairs,
            "raw_clamp_aliases":len(aliases),"linked_wrapper_calls":len(seeds),"outputs_sha256":sha(native),
            "rejected_output_controls":controls,"inputs_sha256":{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in inputs}}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock",type=Path,default=ROOT/"target/original-first-release/unsigned-inputs/nitro-client")
    parser.add_argument("--revised",type=Path,default=ROOT/"target/v2-arm64/cargo/aarch64-unknown-linux-musl/release/nitro-client")
    parser.add_argument("--clang",default="clang")
    parser.add_argument("--lld",default="ld.lld")
    parser.add_argument("--qemu",default="qemu-aarch64")
    print(json.dumps(verify(parser.parse_args()),indent=2))
