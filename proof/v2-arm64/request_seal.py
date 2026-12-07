"""Recheck the linked revised client's request seal using its original positive proof."""
import argparse
import ctypes
import hashlib
import gzip
from importlib.metadata import version
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path.cwd()
DECODER = ROOT / "proof/model-decoder"
STOCK = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REVISED = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
SEAL = "b8db9284f91820c903d97b022c660e430a4e799827dfafb68ce150ae5302055f"
HANDOFF = "3da5b1e568217e0987f237a75b6b4ef8184cfe17f79678a446a1a9f178310d62"
LIBRARIES = {
    "libbitwuzla-495c4b8f.so.0": "457bec64965a803d45b821af6ffc5e03fba1803bb6d1a8a9b727dcff827862c2",
    "libz3-b6cc142a.so": "0c8462f8f5cbfff5e5b5461915a85103a56c1959d1da81a1eafcad7cb47dd528",
    "libcapstone-03fe7a41.so.5": "c571a61a2326de66eb79518f55cbb86aa81e3ea5cc0249510755ff82469cd19d",
}
LIVE = {0x514a08:"memcpy", 0x517220:"memset", 0x517230:"memcpy", 0x517298:"memset", 0x5172a8:"memcpy"}
COLD = {0x513994,0x5139a8,0x514d78,0x514d88,0x514d98,0x514da0,0x514dac,0x514db4,
        0x514dc4,0x517400,0x517408,0x517414}
VERIFIER_EDITS = {
    "client_request_seal.py":{"0x56C2F0":"0x56C310", "0x56C480":"0x56C4A0"},
    "client_response_open.py":{"0x5f0d50":"0x5f0d70", "pc!=0x56c480":"pc!=0x56c4a0"},
}

def digest(b):
    return hashlib.sha256(b).hexdigest()

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def archived(path, expected):
    blob=path.read_bytes()
    require(digest(blob)==expected, "different input " + str(path))
    return json.loads(blob)

def section(elf, pc, size, required=0):
    ph=struct.unpack_from("<Q",elf,32)[0]
    stride,count=struct.unpack_from("<HH",elf,54)
    for i in range(count):
        kind,flags,offset,base,_,length,_,_=struct.unpack_from("<IIQQQQQQ",elf,ph+i*stride)
        if kind==1 and flags&required==required and base<=pc<=pc+size<=base+length:
            return elf[offset+pc-base:offset+pc-base+size]
    raise ValueError("address outside required ELF segment " + hex(pc))

def symbols(elf):
    out={}
    for row in subprocess.check_output(["nm","-nS",elf],text=True).splitlines():
        item=row.split(maxsplit=3)
        if len(item) == 4 and item[2] in {"T", "t"}:
            out[item[3]] = (int(item[0], 16), int(item[1], 16))
    return out

def inventory(paths,images,baseline,caller):
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    tables=[symbols(path) for path in paths]
    md=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    found,changed={},{}
    for k,row in baseline["symbols"].items():
        symbol=row["symbol"]
        pcs=[table[symbol] for table in tables]
        require(pcs[0]==(int(row["pc"],16),row["bytes"]) and pcs[0][1]==pcs[1][1],"different symbol " + k)
        raw=[section(elf,pc,n,1) for elf,(pc,n) in zip(images,pcs)]
        require(digest(raw[0])==row["sha256"],"different reference range " + k)
        found[k]={"pc":hex(pcs[1][0]), "bytes":pcs[1][1],"sha256":digest(raw[1]),"identical":raw[0]==raw[1]}
        if raw[0] == raw[1]:
            continue
        require(pcs[0]==pcs[1],"unexpected displaced changed routine")
        for offset in range(0,len(raw[0]),4):
            a,b=[r[offset:offset+4] for r in raw]
            if a == b:
                continue
            pc=pcs[0][0]+offset
            left,right=[next(md.disasm(ins,pc)) for ins in (a,b)]
            require(left.mnemonic==right.mnemonic and left.mnemonic in {"bl","adr"}, "changed operation at "+hex(pc))
            old,dest=[v.op_str.rsplit("#",1) for v in (left,right)]
            require(old[0]==dest[0] and int(old[1],16)+32==int(dest[1],16), "different relocation at "+hex(pc))
            if left.mnemonic=="bl":
                names={name for name,(addr,_) in tables[0].items() if addr==int(old[1],16)}
                require(any(name in tables[1] and tables[1][name][0]==int(dest[1],16) for name in names),"different call target")
                if pc in LIVE:
                    require(LIVE[pc] in names, "changed provider input helper")
            changed[pc]={"routine":k,"stock":left.mnemonic+" "+left.op_str,"revised":right.mnemonic+" "+right.op_str}
    require(set(changed)==set(LIVE)|COLD,"different instruction change set")
    equal={k for k,v in found.items() if v["identical"]}
    inv=caller["provider_instruction_ranges"]
    require(set(inv["identical_instruction_ranges"])==equal and set(inv["remaining_ranges"])==set(found)-equal,
            "different caller provider inventory")
    for name,v in inv["identical_instruction_ranges"].items():
        require(v["sha256"]==found[name]["sha256"] and v["revised_pc"]==found[name]["pc"],"different caller leaf")
    for image,vt in zip(images,(0x5f0d50,0x5f0d70)):
        require(section(image,0x201200,16)==b"expand 32-byte k" and section(image,0x22e340,32)==bytes(32),
                "different native ChaCha constants")
        require(struct.unpack("<QQ",section(image,vt+32,16))==(0x514518,0x5149b8),"different selected cipher table")
    return found,changed


def stage(tmp):
    for name, rel in VERIFIER_EDITS.items():
        source=(DECODER/name).read_text()
        for old,new in rel.items():
            require(source.count(old)==1,"different proof address anchor " + old)
            source=source.replace(old,new)
        (tmp/name).write_text(source)
    sys.path[:0]=[str(tmp),str(DECODER)]
    return {k:digest((tmp/k).read_bytes()) for k in VERIFIER_EDITS}


def bitwuzla_input(queries):
    # Loading Triton first resolves the matching bundled shared libraries.
    import triton
    libs = Path(triton.__file__).resolve().parent / "triton_library.libs"
    for name, expected in LIBRARIES.items():
        require(digest((libs / name).read_bytes()) == expected, "different solver library " + name)
    shared = libs / "libbitwuzla-495c4b8f.so.0"
    api = ctypes.CDLL(str(shared))
    ptr, char = ctypes.c_void_p, ctypes.c_char_p
    def function(name, result, *arguments):
        target = getattr(api, "bitwuzla_" + name)
        target.argtypes = arguments
        target.restype = result
        return target
    tm = function("term_manager_new", ptr)()
    opts = function("options_new", ptr)()
    parser = function("parser_new", ptr, ptr, ptr, char, ctypes.c_ubyte, char)(
        tm, opts, b"smt2", 2, b"<stdout>")
    error = char()
    function("parser_parse", None, ptr, char, ctypes.c_bool, ctypes.c_bool, ctypes.POINTER(char))(
        parser, str(queries).encode(), False, True, ctypes.byref(error))
    if error.value:
        raise ValueError(error.value.decode())
    function("parser_delete", None, ptr)(parser)
    function("options_delete", None, ptr)(opts)
    function("term_manager_delete", None, ptr)(tm)



def smt(elf,solver,baseline,tmp):
    from client_request_seal import encrypt_claims
    from first_max_machine import bv,decode,eq
    from prefill_machine import declarations,rd,uf_declarations
    from check_large_zero import solve
    units={"aead_noise_encrypt":"client_snow_encrypt","aead_detached_encrypt":"client_detached_encrypt"}
    programs={}
    for key,name in units.items():
        row=baseline["symbols"][name]
        pc=int(row["pc"],16)
        programs[key]=decode(section(elf,pc,row["bytes"],1),pc)
    names,cuts=encrypt_claims(programs)
    header=uf_declarations()+'(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n'+declarations(names)
    sigma=section(elf,0x201200,16)
    header+='(assert '+eq(rd(bv(0x201200),128),bv(int.from_bytes(sigma,"little"),128))+')\n'
    query=header+''.join(f'(push 1)(assert {v})(check-sat)(pop 1)\n' for v in cuts.values())
    results=dict(zip(cuts,solve(solver,query),strict=True))
    require(results==baseline["snow_queries"] and len(cuts)==92,"Snow/AEAD numerical proof differs")
    # This generated corpus contains only expressions and declarations. Adding
    # the corresponding Boolean identity gives unary SMT-LIB operators two
    # operands and has no effect on any other conjunction or disjunction.
    normalized = query.replace("(and ", "(and true ").replace("(or ", "(or false ")
    normalized_z3 = dict(zip(cuts, solve(solver, normalized), strict=True))
    require(normalized_z3 == results, "different result after Boolean identity normalization")
    query_file = tmp / "queries.smt2"
    query_file.write_text(normalized)
    run = subprocess.run([sys.executable, "-B", __file__, "--bitwuzla-input", query_file],
                         text=True, capture_output=True, timeout=90)
    if run.returncode:
        raise ValueError("Bitwuzla rejected the SMT input: " + run.stderr)
    second = dict(zip(cuts, run.stdout.splitlines(), strict=True))
    require(second == results, "Z3 and Bitwuzla disagree on the revised Snow instructions")
    return results, {"original":digest(query.encode()), "normalized":digest(normalized.encode())}


def check(stock, revised, solver):
    handoff = ROOT / "proof/v2-arm64/request-handoff.json"
    baseline=archived(DECODER/"client_request_seal_evidence.json",SEAL)
    caller=archived(handoff,HANDOFF)
    require(caller["stock_elf_sha256"]==STOCK and caller["revised_elf_sha256"]==REVISED,"wrong handoff parents")
    require(caller["checker_sha256"] == digest(handoff.with_name("request_handoff.py").read_bytes()),
            "different published revised request handoff checker")
    for path, expected in (baseline["input_sha256"]|baseline["parents_sha256"]).items():
        require(digest((ROOT/path).read_bytes())==expected,"different archived proof source "+path)
    images=[stock.read_bytes(),revised.read_bytes()]
    require([digest(image) for image in images]==[STOCK,REVISED],"different ARM64 clients")
    require(digest(solver.read_bytes())==baseline["tools_sha256"]["solver"],"different SMT solver")
    require(version("triton-library")==baseline["triton"] and version("capstone")=="5.0.7","different decoders")
    ranges, changes = inventory([stock,revised], images, baseline, caller)
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        verifiers=stage(tmp)
        from client_request_seal import public_adapter,one_time_key,drop_stream,payload_tail
        from client_response_stream import zero_bulk
        cuts,query_hash=smt(images[1],solver,baseline,tmp)
        traces={
          "public/exact_count":public_adapter(images[1],True),
          "public/wrong_count":public_adapter(images[1],False),
          "chacha/block_zero_key":one_time_key(images[1]),
          "chacha/drop_stream":drop_stream(images[1]),
          "chacha/zero_bulk":zero_bulk(images[1]),
        }
        for residue in range(64):
            traces[f"chacha/payload_tail/{residue}"]=payload_tail(images[1],residue)
        for name, actual in traces.items():
            require(actual==baseline["traces"][name],"different executed checks "+name)
    transcript = json.loads((ROOT / "experiments/static-sha256/noise-transcript-evidence.json").read_bytes())
    for name, theorem in baseline["hol_statement_sha256"].items():
        if name == "CANDIDATE_MUSL_MEMCPY":
            log = gzip.decompress((DECODER / "snow-open-complete-kernel.log.gz").read_bytes()).decode()
            text = log.split("ZDR_THEOREM " + name + "\n")[1].split("\nZDR_END_THEOREM " + name + "\n")[0]
            require(text.startswith("|- forall pc ") and digest(text.encode()) == theorem,
                    "different position-independent copy theorem")
        else:
            require(transcript["all_statements_sha256"][name] == theorem, "different HOL theorem " + name)
    return {"schema":"fv-zdr-revised-arm64-client-request-seal/v1",
        "checker_sha256":digest(Path(__file__).read_bytes()),
        "triton":version("triton-library"), "capstone":version("capstone"),
        "stock_checker_capstone":baseline["capstone"], "solver_libraries_sha256":LIBRARIES,
        "z3_executable_sha256":digest(solver.read_bytes()), "stock_client_sha256":STOCK,"revised_client_sha256":REVISED,"stock_seal_sha256":SEAL,
        "revised_request_handoff_sha256":HANDOFF, "handoff_checker_sha256":caller["checker_sha256"],"ranges":ranges,
        "changed_native_instructions":{hex(k):changes[k] for k in sorted(changes)},"staged_verifiers_sha256":verifiers,
        "snow_smt_solvers":["Z3","Bitwuzla"], "snow_queries":cuts,"queries_sha256":query_hash,"traces":traces,
        "common_constants":{"cipher_table":["0x5f0d50","0x5f0d70"],
                            "set":"0x514518","encrypt":"0x5149b8","sigma":"0x201200","zero_key":"0x22e340"},
        "residual_contracts":["Established fresh T1 channel and serialized input from the pinned same-client caller",
                              "Aligned live stack, disjoint live source and output of exactly input length plus 16",
                              "Ordinary return from the linked arithmetic and memory-copy leaves under their HOL preconditions",
                              "Allocation, scheduling and transmission after the seal follow separate interfaces"],
        "hol_statement_sha256":baseline["hol_statement_sha256"],"lengths":baseline["lengths"],
        "total_checked_conditions":sum(t["obligations"] for t in traces.values()),
        "total_unsat_batches":{s:sum(t["unsat_batches"][s] for t in traces.values()) for s in ("Z3","Bitwuzla")}}


if __name__=="__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--bitwuzla-input":
        bitwuzla_input(Path(sys.argv[2]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("stock", type=Path)
        parser.add_argument("revised", type=Path)
        parser.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
        print(json.dumps(check(**vars(parser.parse_args())), indent=2, sort_keys=True))
