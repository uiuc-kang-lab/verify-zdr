#!/usr/bin/env python3
"""Replay the service-image overlay theorem in a fresh HOL Light process."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

from images import CODE, CONSTANTS, EXPERIMENT, HERE, NAME, PARENT, SLOTS, Image, bind, inspect, overlay, require, sha
from stage import BLOCKS, stage

MODEL = "ca252a80e9c5d09f7316b76d4070ede99dd54fce9412ee17c59ad362bf890a7c"
PARENT_HASH = "3716fab309b8440d0227e0928bc87b1b091554912aa1498865ad110a36768102"
EXPORTS = ("SERVICE_CONSTRUCTOR_OVERLAY_ENTRY", "SERVICE_CONSTRUCTOR_OVERLAY_RETURN",
           "SERVICE_CONSTRUCTOR_BINDING_ALIAS_CONTROL")
CORE = {"hol_lib.cmxa":"405d40842f073bd647e7b6337c2db4f92f9f4a54ad5e18b7b99aea6139537875",
        "hol_lib.a":"4e9a9966032a52e67a1d651f06b44cc2bd70af840a70f1b7d2db5e404b9afa50",
        "hol_lib.cmi":"858e8475e0caadf46cd1dfe58009ce25f49ba36f60ced9259fdffac03c55e49e"}


def canonical_model(program, hol, model):
    # The original authenticated program also embeds this entire inlined body.
    # Only loader-provided source location prefixes differ across workspaces.
    start = program.index(f"(* {model}/arm/proofs/base.ml *)")
    end_mark = '("base.ml", Bytes.to_string digest)::!loaded_files;;\n'
    end = program.index(end_mark, program.index("let ARM_MK_EXEC_RULE",start)) + len(end_mark)
    return program[start:end].replace(str(model)+"/","$S2N/").replace(str(hol)+"/","$HOL/")


def run(work, hol, model):
    for path,digest in CORE.items():
        require(sha((hol/path).read_bytes())==digest, f"pinned HOL native core {path}")
    env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLDIR=str(hol),HOLLIGHT_USE_MODULE="1",ZDR_TRANSFER_DIR=str(work))
    for k in ("HOLLIGHT_LOAD_PATH","HOLLIGHT_DIR_PREFIX","OCAMLPATH","OCAMLINIT","OCAMLPARAM","OCAMLLIB"):
        env.pop(k,None)
    def command(name,argv,cwd):
        log=work/(name+".log")
        with log.open("w") as f:
            result=subprocess.run(argv,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200)
        require(result.returncode==0,f"{name} failed: {log.read_text()[-1000:]}")
    (work/"model_input.ml").write_text('loadt "arm/proofs/base.ml";;\n')
    command("inline",["ocaml",hol/"inline_load.ml",work/"model_input.ml",work/"arm_base.ml"],model)
    require(sha(canonical_model((work/"arm_base.ml").read_text(),hol,model).encode())==MODEL,
            "different inlined canonical ARM model")
    command("base",[hol/"hol.sh","compile","arm_base.ml","-w","-a"],work)
    command("article",[hol/"hol.sh","compile","focused.ml","-I",".","-w","-a"],work)
    command("link",["ocamlfind","ocamlopt","-package","zarith,unix","-linkpkg","-I",hol,
                    "hol_lib.cmxa","arm_base.cmx","focused.cmx","-o","proof.native"],work)
    command("kernel",[work/"proof.native"],model)
    return (work/"kernel.log").read_text()


def inventory(log, parent_digest):
    require(log.rstrip().endswith("ZDR_TRANSFER_COMPLETE"),"unfinished kernel")
    recovered=re.findall(r"^ZDR_PARENT_SCHEMA\n(.*?)\nZDR_PARENT_END$",log,re.M|re.S)
    require(len(recovered)==1 and sha(" ".join(recovered[0].split()).encode())==parent_digest,
            "parsed parent statement differs from authenticated kernel output")
    results={}
    for name in EXPORTS:
        matches=re.findall(rf"^ZDR_THEOREM {name}\n(.*?)\nZDR_END_THEOREM {name}$",log,re.M|re.S)
        require(len(matches)==1 and matches[0].startswith("|- "),"missing or duplicate closed export "+name)
        results[name]=sha(" ".join(matches[0].split()).encode())
    fixed={tuple(map(int,row)) for row in re.findall(r"^ZDR_FIXED word (\d+) \| (\d+)$",log,re.M)}
    require(fixed==set(CONSTANTS)|{(a,n) for _,_,a,n in CODE},"different kernel fixed footprint")
    registers=sorted(re.findall(r"^ZDR_REGISTER (\w+)$",log,re.M))
    require(registers==sorted(("PC","SP","X0","X1","X3","X8","X30")),"different entry registers")
    dynamic=sorted(re.findall(r"^ZDR_RUNTIME (.+?) \| (\d+)$",log,re.M))
    wanted=[("binding","32"),("private","32")]+[(f"word_add receiver (word {n})","8") for n in (8,24,32,40)]
    require(dynamic==sorted(wanted),"different dynamic footprint")
    return results,registers,[[a,int(n)] for a,n in dynamic]


def controls(original, parent):
    def altered(address):
        segment=next(x for x in original.loads if x[0]<=address<x[0]+x[1])
        raw=bytearray(original.data)
        raw[segment[-1]+address-segment[0]]^=1
        return Image(bytes(raw))
    def rejected(operation, expected):
        try:
            operation()
        except ValueError as err:
            require(str(err).startswith(expected),f"wrong rejection: {err}")
            return str(err)
        raise ValueError("control accepted")
    return {
        "mutated_public_key_dispatch":rejected(lambda:bind(altered(0xbae428),parent),"required constant"),
        "mutated_constructor_instruction":rejected(lambda:bind(altered(0xb080e0),parent),"HOL import"),
        "unexpected_allocated_byte":rejected(lambda:overlay(original,altered(0x200400)),"load change outside"),
        "runtime_binding_alias":EXPORTS[2],
    }


def report(args, work):
    source,hol,model=(p.resolve() for p in (args.source,args.hol,args.s2n))
    require(sha((source/PARENT).read_bytes())==PARENT_HASH, "unexpected parent receipt")
    profiles,bound,stripped_diff,original,parent=inspect(args.elf,source,work)
    stage(source,work,parent)
    log=run(work,hol,model)
    statements,regs,runtime=inventory(log,parent["statement_sha256"][NAME])
    paths=["check.py","images.py","stage.py","transfer.ml","constructor.term","README.md"]
    return dict(schema=1,scope="service-constructor-image-overlay-to-successful-return",
                parent=dict(receipt_path=str(PARENT),receipt_sha256=PARENT_HASH,statement=NAME,
                            statement_sha256=parent["statement_sha256"][NAME],
                            joint_kernel_log_sha256=parent["joint_kernel_log_sha256"],
                            joint_source_inventory_sha256=parent["joint_source_inventory_sha256"],
                            original_inlined_program_sha256="0c3aa5f3d359fc85c83d2afd41182fc082702025839d84ee3050a10e9ffdc32e"),
                inputs_sha256={**{f"proof/service-handshake-profile-transfer/{f}":sha((HERE/f).read_bytes()) for f in paths},
                               **{str(EXPERIMENT/f):parent["repository_inputs"][str(EXPERIMENT/f)] for f in BLOCKS}},
                parents_sha256={str(PARENT):PARENT_HASH},
                domain_source_sha256={str(EXPERIMENT/f):parent["repository_inputs"][str(EXPERIMENT/f)] for f in BLOCKS},
                profiles=profiles, kernel_fixed_images=bound,
                kernel_fixed_data=[dict(address=hex(a),width=n,little_endian=hex(v)) for (a,n),v in sorted(CONSTANTS.items())],
                register_reads=regs,runtime_byte_reads=runtime,
                overlay_slots=[[hex(a),n] for a,n in SLOTS],stripped_profile_delta=stripped_diff,
                model_sha256=MODEL,hol_core_sha256=CORE,
                focused_input_sha256=sha((work/"focused.ml").read_bytes()),statement_sha256=statements,
                controls=controls(original,parent))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf",nargs=4,type=Path,metavar="ELF",
                        help="original release, original stripped, framed release, framed stripped")
    parser.add_argument("--source",type=Path,default=HERE.parents[1])
    parser.add_argument("--hol",type=Path,required=True)
    parser.add_argument("--s2n",type=Path,required=True)
    parser.add_argument("--work",type=Path,help="fresh directory to retain the program and logs")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--check",type=Path,help="compare every field to the recorded receipt")
    args=parser.parse_args()
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK,(hard,hard))
    if args.work:
        work=args.work.resolve()
        work.mkdir(exist_ok=False,parents=True)
        evidence=report(args,work)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            evidence=report(args,Path(tmp))
    document=json.dumps(evidence,sort_keys=True,indent=2)+"\n"
    if args.check:
        require(args.check.read_text()==document,"different complete receipt")
    if args.output:
        args.output.write_text(document)
    elif not args.check:
        print(document,end="")
    print("Verified two constructor transfer theorems and a binding-alias control.",file=sys.stderr)


if __name__=="__main__":
    main()
