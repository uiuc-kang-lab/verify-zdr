#!/usr/bin/env python3
"""Check the linked BF16 loop initialization, induction and return for all token rows."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import struct
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration, source_dimensions
from check_large_zero import solve
from embedding_paths import State, bv, execute, op, plus, read_le

WIDTH = 1024
VOCAB = 151936
TABLE = 2*WIDTH*VOCAB
BV = "(_ BitVec 64)"
DECL = "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
DECL += "".join(f"(declare-const {v} {BV})\n" for v in
                ["table","row","dst","d","sp","t","i","j","addr","fp","lr",*(f"x{k}" for k in range(31))])


def bind(elf, work):
    with elf.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service image")
    source_dimensions()
    dimensions = dict(re.findall(r"pub const (HIDDEN|VOCAB): usize = ([0-9]+);",
                                 (ROOT / "src/qwen3.rs").read_text()))
    if (int(dimensions["HIDDEN"]),int(dimensions["VOCAB"])) != (WIDTH,VOCAB):
        raise ValueError("linked row dimensions differ from Decoder::step")
    entries = json.loads((HERE / "embedding-layout.json").read_text())
    integration.bind_code(elf, work, digest, entries)
    code = (work / "model_step.bin").read_bytes()
    # The kernel simulates exactly this prefix to and including its BL.
    (work / "step_entry.bin").write_bytes(code[:248])
    return digest, (work / "embedding.bin").read_bytes()


def eq(x,y):
    return op("=",x,y)


def all_of(*terms):
    return op("and", *terms) if terms else "true"


def times(x,k):
    return op("bvmul", x,bv(k))


def claims(code):
    tasks = []
    def add(name, assumes, **goals):
        tasks.append((name, all_of(*assumes), goals))

    pro = State()
    pro.regs[29:31] = ["fp","lr"]
    execute(code, pro, 0, 8, [])
    saved = plus("sp",-16)
    add("entry_spill", [],
        sp=eq(pro.sp,saved), fp=eq(pro.regs[29],saved),
        saved_fp=eq(read_le(pro.memory,saved,8),"fp"),
        saved_lr=eq(read_le(pro.memory,plus(saved,8),8),"lr"),
        frame=op("=>",op("bvuge",op("bvsub","addr",saved),bv(16)),
                 eq(op("select",pro.memory,"addr"),op("select","mem","addr"))))

    ent = State()
    ent.regs[:4] = ["d","t","dst",bv(WIDTH)]
    execute(code, ent, 8, 272, [False,True,False,False,False,True])
    desc = [eq(read_le("mem",plus("d",k),8),v) for k,v in ((0,bv(2)),(8,"table"),(16,bv(TABLE)))]
    add("accepted_token", desc+[op("bvult","t",bv(VOCAB))],
        path=all_of(*ent.path), first_offset=eq(ent.regs[0],bv(0)), source_length=eq(ent.regs[1],bv(2048)),
        row=eq(ent.regs[9],plus("table",times("t",2048))),
        count=eq(ent.regs[10],bv(2048)), destination=eq(ent.regs[2],"dst"),
        row_in_model=op("bvule",plus(times("t",2048),2048),bv(TABLE)))

    # Decoder::step rejects t==VOCAB. Also check the slice guard in the
    # isolated subroutine, whose error continuation enters Rust slice failure.
    edge = State()
    edge.regs[:4] = ["d",bv(VOCAB),"dst",bv(WIDTH)]
    execute(code, edge,8,440,[False,True,True])
    add("first_invalid_row",desc, bounds_branch=all_of(*edge.path))

    lane = State()
    off = times("i",2)
    out = plus("dst",times("i",4))
    lane.regs[0:3] = [off,bv(2048),out]
    lane.regs[9:11] = ["row",bv(2048)]
    execute(code,lane,272,324,[False,False])
    if [size for _,size in lane.reads] != [1,1] or [size for _,size in lane.stores] != [4]:
        raise ValueError("unexpected loop memory access widths")
    a = plus("row",off)
    expected = op("concat",op("concat",op("select","mem",plus(a,1)),op("select","mem",a)),bv(0,16))
    index = op("bvult","i",bv(WIDTH))
    add("lane",[index],
        bounds=all_of(*lane.path), read_low=eq(lane.reads[0][0],a), read_high=eq(lane.reads[1][0],plus(a,1)),
        only_store=eq(lane.stores[0][0],out), value=eq(read_le(lane.memory,out,4),expected),
        next_input=eq(lane.regs[0],times(plus("i",1),2)),
        next_output=eq(lane.regs[2],plus("dst",times(plus("i",1),4))),
        exit_flag=eq(lane.zero,eq(plus("i",1),bv(WIDTH))),
        earlier_lanes=op("=>",op("bvult","j","i"),
                          eq(read_le(lane.memory,plus("dst",times("j",4)),4),
                             read_le("mem",plus("dst",times("j",4)),4))),
        frame=op("=>",op("bvuge",op("bvsub","addr",out),bv(4)),
                 eq(op("select",lane.memory,"addr"),op("select","mem","addr"))))
    lane.path.clear()
    execute(code,lane,324,272,[True])
    add("continue_loop",[index], branch=eq(lane.path[0],op("bvult",plus("i",1),bv(WIDTH))))
    lane.path.clear()
    execute(code,lane,324,412,[False])
    add("finish_loop",[index], branch=eq(lane.path[0],eq(plus("i",1),bv(WIDTH))))
    ret = State()
    pc = execute(code,ret,412,"ret",[])
    add("normal_return",[eq(read_le("mem","sp",8),"fp"),eq(read_le("mem",plus("sp",8),8),"lr")],
        restored_lr=eq(pc,"lr"), restored_fp=eq(ret.regs[29],"fp"), restored_sp=eq(ret.sp,plus("sp",16)))
    # The selected Decoder contains one 4,096-byte x vector at offset 104.
    # Put the per-lane theorem back in the packed-file and decoder coordinates.
    row_offset = times("t",2048)
    offset = plus(row_offset,times("i",2))
    flat = times(plus(times("t",WIDTH),"i"),2)
    add("model_and_activation",[op("bvult","t",bv(VOCAB)),index],
        expected_file_offset=eq(offset,flat),
        both_bytes_in_table=op("bvult",plus(offset,1),bv(TABLE)),
        both_bytes_in_weights=op("bvult",plus(offset,1),bv(1192099840)),
        entire_word_in_x=op("bvult",plus(times("i",4),107),bv(104+4096)))
    return tasks


def check(code,solver,only=None):
    result = {}
    for name,guard,goals in claims(code):
        if only and name != only:
            continue
        query = DECL + f"(assert {guard})\n(check-sat)\n"
        query += "".join(f"(push)\n(assert (not {p}))\n(check-sat)\n(pop)\n" for p in goals.values())
        witness,*answers = solve(solver,query)
        if witness != "sat" or len(answers) != len(goals):
            raise ValueError(f"empty case or missing answer for {name}")
        result[name] = dict(zip(goals,answers))
    return result


def controls(code,solver):
    # Each change is a supported native instruction. Demand a satisfiable
    # counterexample to its named property, independently of the ELF digest.
    cases = [
        ("wrong_token_multiplier",8,0x9b037c69,"accepted_token","row"),
        ("wrong_table_pointer",132,0xf9400808,"accepted_token","row"),
        ("short_loop_limit",264,0xd37ef46a,"accepted_token","count"),
        ("wrong_first_offset",268,0xaa0303e0,"accepted_token","first_offset"),
        ("duplicate_high_byte",304,0x39400108,"lane","value"),
        ("wrong_byte_shift",312,0x5311416b,"lane","value"),
        ("wrong_high_byte_shift",316,0x2a085d68,"lane","value"),
        ("repeated_input_byte",296,0x91000400,"lane","next_input"),
        ("short_destination_stride",320,0xb8002448,"lane","next_output"),
        ("store_source_offset",320,0xb8004440,"lane","value"),
    ]
    result = {}
    for name,offset,replacement,cut,property_name in cases:
        variant = bytearray(code)
        struct.pack_into("<I",variant,offset,replacement)
        if check(variant,solver,cut)[cut][property_name] != "sat":
            raise ValueError(f"{name} survived {cut}.{property_name}")
        result[name] = f"{cut}.{property_name}"
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--solver",type=Path,default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls",action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        digest,code = bind(args.elf,Path(directory))
        results = check(code,args.solver)
        if any(v != "unsat" for case in results.values() for v in case.values()):
            raise ValueError(f"native embedding proof failed: {results}")
        print(json.dumps({"elf_sha256":digest,"queries":results,
                          "controls":controls(code,args.solver) if args.controls else {}},indent=2))
