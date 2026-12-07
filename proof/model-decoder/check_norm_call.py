#!/usr/bin/env python3
"""Prove the real layer-zero BF16 RMS normalization call and its input provenance."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration, source_dimensions
from check_large_zero import solve
from norm_call_path import Address, EMBED, EMBED_RETURN, NORM, SLICE_FAIL, STEP, Trace, equal, term, unsigned_le

WIDTH = 1024
VOCAB = 151936
MODEL_BYTES = 1_192_099_840
WEIGHTS = 2*WIDTH*VOCAB
LAYER_SIZE = 2*15_730_944
LAYER_END = WEIGHTS + LAYER_SIZE
CALL = 0xb3e3f0
RETURN = CALL+4
GEOMETRY = "16-byte-aligned caller stack, aligned decoder and immutable packed model in separate nonwrapping mappings; intact linked instructions"


def both(*clauses):
    return "(and " + " ".join(clauses) + ")"


def offset_range(addresses, region, size):
    return str(all(a.region == region and 0 <= a.offset <= size-8 for a in addresses)).lower()


def subset(addresses, region, expected):
    return str({a.offset for a in addresses if a.region == region} == set(expected)).lower()


def declared():
    args = ["stack","obj","logits","model","token","pos","cap","total","loglen",
            *(f"x{i}" for i in range(31)),*(f"after_x{i}" for i in range(19))]
    return "(set-logic QF_BV)\n"+"".join(f"(declare-const {a} (_ BitVec 64))\n" for a in args)+ "".join(
        f"(declare-const {a} Bool)\n" for a in ["entry_cf","entry_zf","after_cf","after_zf"])


def claims(code):
    groups = {}
    visited = {}
    calls = {}
    first_norm_writes = []
    valid = both(f"(bvult token {term(VOCAB)})",equal("loglen",VOCAB),"(bvult pos cap)")
    for short in (False,True):
        state = Trace()
        state.execute(code,[True,False,False,False,True,False],{EMBED})
        initial_path = both(*state.path)
        known_prefix = both(valid,unsigned_le(WEIGHTS,"total"))
        if not short:
            desc = Address("stack",272)
            expected = [desc,"token",Address("obj",104),WIDTH]
            groups["embedding_call"] = (known_prefix,{
                "embedding_abi":both(*(equal(a,b) for a,b in zip(state.regs,expected))),
                "embedding_descriptor":both(*(equal(state.slots[desc.plus(k)],v) for k,v in
                                              ((0,2),(8,Address("model")),(16,WEIGHTS)))),
                "caller_owner":equal(state.regs[19],Address("obj")),
                "caller_stack":equal(state.sp,Address("stack")),
                "live_auxiliary_base":equal(state.regs[22],Address("obj",16384)),
                "saved_position":equal(state.slots[Address("stack",128)],"pos"),
                "link":equal(state.regs[30],EMBED_RETURN),
                "stack_writes":offset_range(state.stores,"stack",8576),
                "stack_reads_in_frame":offset_range([a for a in state.reads if a.region=="stack"],"stack",8576),
                "read_guard_and_model_fields":subset(state.reads,"obj",[0,8,16,40,96]),
            })
            # This equivalence is checked without restricting token, logits,
            # position/capacity or the packed length. Constructor facts are a
            # specialization of the success domain.
            groups["entry_domain"] = ("true",{"valid_and_embedding_table":equal(initial_path,known_prefix)})
            visited["entry_to_embedding"] = list(state.pcs)
        state.embedding_return()
        state.pcs.clear()
        state.reads.clear()
        state.stores.clear()
        state.path.clear()
        state.execute(code,[False,True],{0xb3e3c0})
        layer_bounds = list(state.regs[:3])
        state.execute(code,[short],{NORM,NORM+4,SLICE_FAIL})
        actual = both(initial_path,*state.path)
        enough = unsigned_le(LAYER_END,"total")
        wanted = both(known_prefix, f"(not {enough})" if short else enough)
        label = "truncated_layer" if short else "first_norm"
        visited[label] = list(state.pcs)
        calls[label] = list(state.calls)
        groups[label+"_domain"] = ("true",{"exact_native_guard":equal(actual,wanted)})
        expected_dest = SLICE_FAIL if short else NORM
        call_checks = {
            "exit_target":equal(state.pc,expected_dest),
            "slice_start":equal(layer_bounds[0],WEIGHTS),
            "slice_end":equal(layer_bounds[1],LAYER_END),
            "checked_model_length":equal(layer_bounds[2],"total"),
            "caller_stack":equal(state.sp,Address("stack")),
            "layer_zero":equal(state.regs[17],0),
            "only_stack_writes":offset_range(state.stores,"stack",8576),
            "read_decoder_descriptor":subset(state.reads,"obj",[0,8,16]),
            "read_saved_position":subset(state.reads,"stack",[128]),
        }
        if short:
            call_checks["panic_arguments"] = both(*(equal(a,b) for a,b in zip(state.regs,[WEIGHTS,LAYER_END,"total"])))
            call_checks["panic_link"] = equal(state.regs[30],0xb3f560)
        else:
            first_norm_writes = list(state.stores)
            desc = Address("stack",272)
            call_checks.update({
                "activation":equal(state.regs[0],Address("obj",104)),
                "activation_count":equal(state.regs[1],WIDTH),
                "descriptor":equal(state.regs[2],desc),
                "destination":equal(state.regs[3],Address("obj",4200)),
                "destination_count":equal(state.regs[4],WIDTH),
                "bf16_tag":equal(state.slots[desc],2),
                "weight_pointer":equal(state.slots[desc.plus(8)],Address("model",WEIGHTS)),
                "weight_bytes":equal(state.slots[desc.plus(16)],2*WIDTH),
                "return_pc":equal(state.regs[30],RETURN),
                "entire_norm_slice_in_model":unsigned_le(WEIGHTS+2*WIDTH,"total"),
            })
            groups["qualified_model"] = (both(valid,equal("total",MODEL_BYTES)),
                                         {"first_norm_reached":actual})
        groups[label] = (wanted,call_checks)
    return declared(),groups,visited,calls,first_norm_writes


def frame_checks(writes,solver,only=None):
    # Relate the named regions to ordinary mapped byte addresses. Check
    # the *decoded* stores against arbitrary bytes of both live arrays
    # and the weight slice. This makes preservation of the #81 activation
    # explicit across the 86-instruction caller segment.
    declarations = "(set-logic QF_LIA)\n" + "".join(f"(declare-const {x} Int)\n" for x in
        ("stack","obj","model","token_index","lane","byte_in_word","byte_in_bf16","saved_byte","descriptor_byte"))
    def disjoint(a, ae, b, be):
        return f"(or (<= {ae} {b}) (<= {be} {a}))"
    def outside(address,start,end):
        return f"(or (< {address} {start}) (<= {end} {address}))"
    start, end = "(- stack 16)", "(+ stack 8576)"
    obj_end, model_end = "(+ obj 69736)", f"(+ model {MODEL_BYTES})"
    guard = both("(<= 16 stack)", "(<= 0 obj)", "(<= 0 model)",
        "(= (mod (+ stack 8576) 16) 0)", "(= (mod obj 8) 0)",
        "(<= 0 token_index)",f"(< token_index {VOCAB})",
        disjoint(start,end,str(EMBED),str(EMBED+568)),disjoint("obj",obj_end,str(EMBED),str(EMBED+568)),
        *(f"(<= {x} {2**64})" for x in (end,obj_end,model_end)),
        disjoint(start,end,"obj",obj_end),disjoint(start,end,"model",model_end),
        disjoint("obj",obj_end,"model",model_end),"(<= 0 lane)",f"(< lane {WIDTH})",
        "(<= 0 byte_in_word)","(< byte_in_word 4)","(<= 0 byte_in_bf16)","(< byte_in_bf16 2)",
        "(<= 0 saved_byte)","(< saved_byte 8)","(<= 0 descriptor_byte)","(< descriptor_byte 24)")
    activation = "(+ obj 104 (* 4 lane) byte_in_word)"
    destination = "(+ obj 4200 (* 4 lane) byte_in_word)"
    weight = f"(+ model {WEIGHTS} (* 2 lane) byte_in_bf16)"
    actual_stores = [(f"(+ {a.region} {a.offset})", f"(+ {a.region} {a.offset+8})") for a in writes]
    embedding_writes = [(start,"stack"),("(+ obj 104)","(+ obj 4200)")]
    def preserved(address,where):
        return both(*(outside(address,lo,hi) for lo,hi in where))
    row_start = "(+ model (* 2048 token_index))"
    row_end = "(+ model (* 2048 token_index) 2048)"
    properties = {
        "embedding_stack_alignment":both("(= (mod stack 16) 0)","(= (mod (- stack 16) 16) 0)"),
        "embedding_row_and_call_layout":both(f"(<= model {row_start})",f"(<= {row_end} {model_end})",
            disjoint(start,"stack","(+ stack 272)","(+ stack 296)"),
            disjoint(start,"stack",row_start,row_end),
            disjoint(start,"stack","(+ obj 104)","(+ obj 4200)"),
            disjoint("(+ obj 104)","(+ obj 4200)",row_start,row_end),
            disjoint(start,"stack",str(EMBED),str(EMBED+568)),
            disjoint("(+ obj 104)","(+ obj 4200)",str(EMBED),str(EMBED+568))),
        "embedding_preserves_saved_position":preserved("(+ stack 128 saved_byte)",embedding_writes),
        "embedding_preserves_model_descriptor":preserved("(+ obj descriptor_byte)",embedding_writes),
        "caller_preserves_each_activation_byte":preserved(activation,actual_stores),
        "both_segments_preserve_norm_weight_bytes":preserved(weight,embedding_writes+actual_stores),
        "both_segments_preserve_norm_destination":preserved(destination,embedding_writes+actual_stores),
    }
    if only:
        properties = {only:properties[only]}
    script = declarations + f"(assert {guard})\n(check-sat)\n" + "".join(
        f"(push)\n(assert (not {value}))\n(check-sat)\n(pop)\n" for value in properties.values())
    feasible,*answers = solve(solver,script)
    if feasible != "sat" or len(answers) != len(properties):
        raise ValueError("missing separated-memory witness or byte check")
    return dict(zip(properties,answers))


def verify(code, solver, control=None):
    defs,groups,visited,calls,writes = claims(code)
    result = {}
    for name,(guard,checks) in groups.items():
        if control:
            if name != control[0]:
                continue
            checks = {control[1]:checks[control[1]]}
        script = defs+f"(assert {guard})\n(check-sat)\n"
        script += "".join(f"(push)\n(assert (not {p}))\n(check-sat)\n(pop)\n" for p in checks.values())
        feasible,*answers = solve(solver,script)
        if feasible != "sat" or len(answers) != len(checks):
            raise ValueError(f"no feasible witness or missing result in {name}")
        result[name] = dict(zip(checks,answers))
    if not control or control[0] == "byte_preservation":
        result["byte_preservation"] = frame_checks(writes,solver,control[1] if control else None)
    return result,visited,calls


def controls(code,solver):
    # All replacements decode and execute. The named property must admit
    # a semantic counterexample, independent of the ELF and slice hashes.
    changes = [
        ("wrong_embedding_destination",0xb3ddd8,0x9101c262,"embedding_call","embedding_abi"),
        ("duplicate_descriptor_length",0xb3dde8,0xa911a7e9,"embedding_call","embedding_descriptor"),
        ("lose_stored_position",0xb3dd64,0xf90043e8,"embedding_call","saved_position"),
        ("start_at_layer_one",0xb3de58,0x52800031,"first_norm","slice_start"),
        ("shorten_layer_end",0xb3def8,0x5281000a,"first_norm","slice_end"),
        ("accept_truncated_layer",0xb3e3c0,0xeb02001f,"first_norm_domain","exact_native_guard"),
        ("skip_last_valid_length",0xb3e3c4,0x54008c82,"first_norm_domain","exact_native_guard"),
        ("write_into_activation",0xb3def0,0xf900566b,"byte_preservation","caller_preserves_each_activation_byte"),
        ("wrong_hidden_input",0xb3e3d4,0x9101b260,"first_norm","activation"),
        ("wrong_output_array",0xb3de60,0x52820d9b,"first_norm","destination"),
        ("wrong_bf16_tag",0xb3e3d0,0x52800038,"first_norm","bf16_tag"),
        ("wrong_norm_weights",0xb3e3c8,0x8b010117,"first_norm","weight_pointer"),
        ("short_norm_weights",0xb3e3cc,0x52808008,"first_norm","weight_bytes"),
        ("wrong_output_count",0xb3e3e4,0x52804004,"first_norm","destination_count"),
        ("different_native_target",CALL,0x97fff0b5,"first_norm","exit_target"),
    ]
    rejected = {}
    for name,pc,replacement,group,claim in changes:
        mutant = bytearray(code)
        struct.pack_into("<I", mutant, pc-STEP, replacement)
        results,_,_ = verify(mutant,solver,(group,claim))
        if results[group][claim] != "sat":
            raise ValueError(f"{name} survived {group}.{claim}")
        rejected[name] = f"{group}.{claim}"
    return rejected


def run(elf,solver,test_controls):
    source_dimensions()
    with elf.open("rb") as src:
        digest = hashlib.file_digest(src,"sha256").hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown proof image")
    entries = json.loads((HERE/"embedding-layout.json").read_text())
    entries.update(json.loads((HERE/"norm-call-layout.json").read_text()))
    receipt = json.loads((HERE/"embedding-evidence.json").read_text())
    for theorem in ("CANDIDATE_BF16_EMBED_RETURN","CANDIDATE_BF16_INITIAL_ACTIVATION"):
        if theorem not in receipt["kernel_judgments"]:
            raise ValueError("missing checked embedding contract")
    for name in ("embedding_return.ml","embedding_activation.ml"):
        if hashlib.sha256((HERE/name).read_bytes()).hexdigest() != receipt["source_sha256"]["proof/model-decoder/"+name]:
            raise ValueError("embedding contract source changed")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        integration.bind_code(elf,work,digest,entries)
        code = (work/"model_step.bin").read_bytes()
        positive,pcs,calls = verify(code,solver)
        if any(ans != "unsat" for group in positive.values() for ans in group.values()):
            raise ValueError(f"false native obligation: {positive}")
        expected_calls = [(0xb3ddf0,EMBED)]
        if calls["first_norm"] != expected_calls+[(CALL,NORM)] or calls["truncated_layer"] != expected_calls+[(0xb3f55c,SLICE_FAIL)]:
            raise ValueError("unexpected intervening call")
        return {"elf_sha256":digest, "geometry":GEOMETRY, "queries":positive,
                "instruction_counts":{k:len(v) for k,v in pcs.items()},
                "calls":{k:[[hex(a),hex(b)] for a,b in v] for k,v in calls.items()},
                "controls":controls(code,solver) if test_controls else {}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls",action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.elf,args.solver,args.controls),indent=2))
