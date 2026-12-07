"""Transfer the checked UTF-8 machine proof across the linker's table relocation."""
import hashlib
import json
import struct


def verify(data, symbol, loads, receipt, client):
    ref = json.loads(receipt.read_bytes())["common_machine_results"]
    pc, size = symbol("core::str::converts::from_utf8", exact=True)
    def segment(address, length, permission):
        [value] = [s[address-a:address-a+length] for a, (flags, s, _) in loads(data)
                   if flags & permission and a <= address and address+length <= a+len(s)]
        return value
    code = bytearray(segment(pc, size, 1))
    if size != ref["symbol"]["bytes"]:
        raise ValueError("changed UTF-8 routine extent")
    first, second = struct.unpack_from("<II", code, 20)
    def displacement(word):
        imm = ((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3)
        return (imm ^ (1 << 20)) - (1 << 20)
    if client:
        if first & 0x9f00001f != 0x9000000c or second & 0xffc003ff != 0x9100018c:
            raise ValueError("expected ADRP x12 followed by unshifted ADD x12,x12")
        table = ((pc+20) & ~4095) + (displacement(first) << 12) + ((second >> 10) & 4095)
    else:
        if first != 0xd503201f or second & 0x9f00001f != 0x1000000c:
            raise ValueError("expected NOP followed by ADR x12")
        table = pc+24+displacement(second)
    if hashlib.sha256(segment(table, 256, 4)).hexdigest() != ref["class_table"]["sha256"]:
        raise ValueError("relocation selects another UTF-8 class table")
    old = int(ref["class_table"]["address"], 16) - (int(ref["symbol"]["pc"], 16)+24)
    if not -(1<<20) <= old < 1<<20:
        raise ValueError("out-of-range reference ADR displacement")
    reference_adr = 0x1000000c | ((old & 3) << 29) | (((old >> 2) & 0x7ffff) << 5)
    struct.pack_into("<II", code, 20, 0xd503201f, reference_adr)
    if hashlib.sha256(code).hexdigest() != ref["symbol"]["sha256"]:
        raise ValueError("UTF-8 routine differs outside its verified relocation")
    return {"pc":hex(pc), "instructions":size//4, "class_table":hex(table),
            "reference_code_sha256":ref["symbol"]["sha256"], "class_table_sha256":ref["class_table"]["sha256"]}
