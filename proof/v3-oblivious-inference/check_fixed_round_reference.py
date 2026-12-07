"""Replay the enrolled addressed helper's generation loop and sealed private reader."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

from addressed_reference import FIXED_ROUND_REFERENCE, decode_record, executable_options, sealed_reference
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_reply_output import check as check_reply
from check_rounds import RoundLayout, round_flow
from check_sqrt import disassemble
from check_wipe import block
from compare_response_decoder import Image


def check(path):
    image = Image(path, FIXED_ROUND_REFERENCE)
    start, _, generator = disassemble(path, "9v3_decode8generate")
    code = instructions(path, "9v3_decode8generate", "T")
    step = start + 0x181
    if not image.names[indirect_target(image, code[step])].endswith("7Decoder4step"):
        raise ValueError("different fixed-round decoder step")
    entry, first, exit_pc = (start + offset for offset in (0x10f, 0xb0, 0x26d))
    block(code, start+0x93, f"xor %r13d,%r13d\nmovl $0x0,0xc(%rsp)\nxor %edi,%edi\njmp {entry:x}")
    block(code, first, "inc %r13")
    block(code, start+0x102, f"cmp $0x106,%r13\nje {exit_pc:x}")
    layout = RoundLayout(entry,first,exit_pc,step,code[step][1].split()[1],"r13")
    count = round_flow(generator,layout)
    evaluator, = {addr for addr,name in image.names.items() if "7v3_wire8evaluate" in name}
    for suffix in ("4main","7standby"):
        caller = instructions(path,"17v3_private_record"+suffix,"t")
        if sum(op == f"call {evaluator:x}" for _,op in caller.values()) != 1:
            raise ValueError("missing evaluator in prepare or standby")
    body = instructions(path,image.names[evaluator],"t")
    targets = [image.names.get(image.slots.get(item[0] + int(item[1].split("*")[1].split("(")[0],16)),"") for item in body.values()
               if re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",item[1])]
    for suffix in ("7v3_wire14decode_request","9v3_decode8generate","7v3_wire12encode_reply"):
        if sum(name.endswith(suffix) for name in targets) != 1:
            raise ValueError("unexpected evaluator calls")
    checked = check_reply(path)
    with sealed_reference(path, path.stat().st_size, FIXED_ROUND_REFERENCE) as fd:
        for count_word, first_word, second_word, expected in (
                (0,0,0,None), (2,151669,0,None), (2,0,151669,None),
                (1,151645,1,None), (1,151645,0,b""), (2,56940,56940,b" "*256)):
            record = struct.pack(">4sIII",b"V3A1",count_word,first_word,second_word)
            raw = subprocess.run([path,"open"],input=record,capture_output=True,timeout=15,
                                 **executable_options(fd))
            outcome = (1,b"",b'Error: "no answer"\n') if expected is None else (0,expected,b"")
            if (raw.returncode,raw.stdout,raw.stderr) != outcome or decode_record(path,record,code_fd=fd) != expected:
                raise ValueError("sealed reader changed outcome or disclosed a refusal class")
    return count, checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper",type=Path)
    count, checked = check(parser.parse_args().helper)
    print(f"{count} reachable generator instructions checked, {checked:,} instructions through reply return")
