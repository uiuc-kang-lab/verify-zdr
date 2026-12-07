"""Check the retained guest's second-flight writer through its final return."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
MACHINE = runpy.run_path(str(PROOF / "padded-cancellation-observer/machine.py"))
Function = runpy.run_path(str(PROOF / "padded-client-socket-binding/check.py"))["Function"]
compare = runpy.run_path(str(PROOF / "padded-service-request-read/loop.py"))["compare"]


def check(path, solver):
    data = path.read_bytes()
    io = json.loads((PROOF / "padded-cancellation-successor/io-evidence.json").read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    if digest != io["service"]["sha256"]:
        raise ValueError("incorrect service executable")
    symbols = MACHINE["symbols"](path)
    segments = list(MACHINE["loads"](data))

    def function(prefix):
        [(pc, size)] = [r for name, r in symbols.items() if name.startswith(prefix)]
        [code] = [b[pc-a:pc-a+size] for a, (flags,b,_) in segments
                  if flags & 1 and a <= pc and pc+size <= a+len(b)]
        return Function(code, pc, size)

    caller = function("confined_nitro::protocol::serve_model::<")
    writer = function("confined_boundary::effects::write_frame::<")
    call = 0xb06724
    caller.word(call, f"bl #{writer.base:#x}")
    for register, define, text in [
        ("x1",0xb06708,"add x1, sp, #0x660"),
        ("x2",0xb0670c,"mov w2, #0x30"),
        ("x3",0xb06710,"mov w3, #0x30"),
    ]:
        caller.word(define,text)
        caller.use(call,register,define)

    base = writer.base
    writes = {base+0x74,base+0xb8}
    steps = {base+0x78,base+0xbc}
    calls = {pc for pc, ins in writer.code.items() if ins.mnemonic in ("bl","blr","svc","br")}
    if calls != writes | steps:
        raise ValueError("unclassified call or system instruction")
    for pc in writes:
        writer.word(pc,"bl #0xb0f5d0")
    for pc in steps:
        writer.word(pc,"bl #0xb13a14")
    writer.word(base+0x34,"mov x19, x2")
    writer.use(base+0x34,"x2","entry")
    writer.word(base+0x40,"mov x22, xzr")
    writer.word(base+0x48,"mov w23, #4")
    writer.word(base+0x94,"mov x22, xzr")
    ops = {pc-base:(i.mnemonic,i.op_str) for pc,i in writer.code.items()}
    for begin, done, total, size in [(0x68,0x90,"x23",4),(0xac,0xd4,"x19",48)]:
        pointer = "x24" if size==4 else "x20"
        writer.word(base+begin,"add x1, "+pointer+", x22")
        writer.word(base+begin+4,"sub x2, "+total+", x22")
        writer.use(base+begin+4,total,base+(0x48 if size==4 else 0x34))
        writer.word(base+begin+8,"mov x0, x21")
        result,_ = compare(str(solver),ops,base,begin+20,begin,done,0xf0,total,size)
        if result != "unsat":
            raise ValueError("incorrect remaining-count or retry transition")
    for index, text in enumerate([
        "mov w0, #0xff","ldp x20, x19, [sp, #0x40]","ldp x22, x21, [sp, #0x30]",
        "ldp x24, x23, [sp, #0x20]","ldp x29, x30, [sp, #0x10]","add sp, sp, #0x50","ret",
    ]):
        writer.word(base+0xd4+4*index,text)
    return {"service_sha256":digest,"second_flight_writer_call":hex(call),
            "header_and_body_calls":[hex(pc) for pc in sorted(writes)],
            "checked_lengths":[4,48],"success_epilogue":hex(base+0xd4),
            "success_return":hex(base+0xec),"separate_flush_call":False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("solver",type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.service,args.solver), indent=2))
