"""Check the enrolled x86 selector from its successful wait edge to handler return."""
import argparse
import json
from pathlib import Path
import tempfile

from canonical_candidate_profile import SUPERVISED, SUPERVISED_IMAGES, check_supervised_service
from check_cache import instructions
from check_sqrt import output
from check_wipe import block

def handler(image):
    symbol, = [line.split()[-1] for line in output("nm", image).splitlines()
               if "16supervised_modelNtB5_8AtCutoff" in line and line.endswith("11composition7Handler6invoke")]
    return instructions(image, symbol, "T")


def selector(image):
    code = handler(image)
    base = min(code)
    # Two checked compiler layouts use the same byte selector after a
    # successful wait. The layout test identifies the worker prologue.
    expanded = code.get(base+0xa, (None, ""))[1] == "sub $0xc98,%rsp"
    if expanded:
        start, finish = base+0x701, base+0x3a8
        block(code,base+0x11,"mov %rcx,%r12")
        block(code,base+0x2b,"mov %rdi,%r13")
        block(code,base+0x35f,f"mov 0x6c(%rbx),%edi\ncmp $0xffffffff,%edi\nje {start:x}")
        ready = block(code,base+0x6f5,f"mov 0x6c(%rbx),%edi\ncmp $0xffffffff,%edi\njne {base+0x36b:x}")
        context, output_reg, spill = "%r13", "%r12", "0x40"
    else:
        start, finish = base+0x1bb, base+0x191
        block(code,base+0xe,"mov %rcx,%rbx")
        block(code,base+0x24,"mov %rdi,%r14")
        block(code,base+0x14d,f"mov 0x6c(%r15),%edi\ncmp $0xffffffff,%edi\nje {start:x}")
        ready = block(code,base+0x1b2,f"mov 0x6c(%r15),%edi\ncmp $0xffffffff,%edi\njne {base+0x156:x}")
        context, output_reg, spill = "%r14", "%rbx", "0x8"
    if ready != start:
        raise ValueError("different wait continuation")

    # NEG sets CF iff the loaded byte was nonzero. The MOV preserves CF,
    # and SBB edx,edx yields 0 or -1. EAX remains the Complete discriminant.
    pc = block(code, start, f"""mov 0x18({context}),%rcx
movzbl 0x10(%rcx),%edx
xor %eax,%eax
neg %dl
mov $0x0,%edx
sbb %edx,%edx
mov %dl,{spill}(%rsp)
lea {spill}(%rsp),%rdx
movzbl {spill}(%rsp),%edx""")
    for i in range(16):
        displacement = hex(i) if i else ""
        # Last load reuses ECX only after taking its effective address.
        reg, byte = ("%ecx", "%cl") if i == 15 else ("%esi", "%sil")
        expected = (f"movzbl {displacement}(%rcx),{reg}\nand %dl,{byte}\n"
                    f"mov {byte},{displacement}({output_reg})")
        try:
            pc = block(code, pc, expected)
        except ValueError as exc:
            raise ValueError(f"selector lane {i}: {exc}") from exc
    if pc != base + (0x7df if expanded else 0x288):
        raise ValueError("different end of unrolled selector")
    block(code, pc, f"jmp {finish:x}")
    if expanded:
        end = block(code,finish,"""mov $0x10,%edx
add $0xc98,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    else:
        end = block(code, finish, """mov $0x10,%edx
add $0x848,%rsp
pop %rbx
pop %r12
pop %r14
pop %r15
ret""")
    return {
        "start": hex(start), "return": hex(end - 1),
        "instructions_through_ret": sum(start <= addr <= pc or finish <= addr < end for addr in code),
        "conditional_branches": 0, "addresses_depending_on_eligibility_or_loaded_bytes": 0,
        "scope": "valid disjoint slot, output and stack at the successful wait edge; fixed object bases and return address; ordinary x86 execution",
        "slot_pointer_load": "handler+24", "eligibility_load": "slot+16",
        "mask_spill_and_reload": f"rsp+{int(spill,16)}",
        "alternating_byte_load_store_offsets": list(range(16)),
        "result": "Complete(16), each output[i] = loaded[i] if eligible else 0",
    }


def mutation_control(service):
    code = handler(service)
    base = min(code)
    expanded = code.get(base+0xa, (None, ""))[1] == "sub $0xc98,%rsp"
    load_eight = base + (0x780 if expanded else 0x232)
    fields, = [line.split() for line in output("objdump", "-h", service).splitlines()
               if line.split()[1:2] == [".text"]]
    size, address, file_offset = (int(fields[i], 16) for i in (2, 3, 5))
    if not address <= load_eight <= address + size - 4:
        raise ValueError("lane-eight load outside text")
    offset = file_offset + load_eight - address
    binary = bytearray(service.read_bytes())
    if binary[offset:offset + 4] != bytes.fromhex("0f b6 71 08"):
        raise ValueError("unexpected lane-eight instruction encoding")
    binary[offset + 3] = 7
    with tempfile.TemporaryDirectory() as temp:
        changed = Path(temp) / "changed.elf"
        changed.write_bytes(binary)
        # Apply the instruction check itself; an enrollment-hash refusal
        # would not test whether the lane proof notices a wrong address.
        try:
            selector(changed)
        except ValueError as exc:
            if str(exc) != "selector lane 8: different instruction: movzbl 0x7(%rcx),%esi":
                raise
            return str(exc)
        raise ValueError("wrong selector load accepted")


def check(service, profile=SUPERVISED):
    identity = check_supervised_service(service, profile)
    return {"service": identity, "trace": selector(service), "rejected_mutation": mutation_control(service)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    parser.add_argument("--candidate-profile", choices=tuple(SUPERVISED_IMAGES), default=SUPERVISED)
    args = parser.parse_args()
    print(json.dumps(check(args.service, args.candidate_profile), indent=2))
