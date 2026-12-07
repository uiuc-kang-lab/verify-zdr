"""Transfer the ordinary decoder instruction price to the joined-service release."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
import json
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

from check_admitted_ordering import UNPACK_SERVICE
from check_cache import instructions
from check_bpe_tables_native import indirect_target
from check_wipe import block
from check_enrolled_step_helpers import check_current
from check_exchange_service import generator_caller_count, generator_wipes
from check_joined_placement import placement
from check_pack_bounds import solver_path
from check_specialized_initializer import worker_guard
from compare_response_decoder import Image
from host_task_lifecycle import require
from joined_service_enrollment import release


def equal_code(old, new):
    require(old == new, "linked instruction, reference, or target differs")


def reachable(before, after):
    entry, = [n for n in before.functions if n.endswith("9v3_decode8generate")]
    pending, routines, external = [entry], {}, set()
    while pending:
        name = pending.pop()
        if name in routines:
            continue
        before.edges.clear()
        after.edges.clear()
        old = before.instructions(name)
        new = after.instructions(name)
        equal_code(old, new)
        require(before.edges == after.edges, "different linked destinations")
        routines[name] = len(old)
        for dest in before.edges:
            if dest in before.functions:
                pending.append(dest)
            else:
                external.add(dest)
    # These three panic arcs are unreachable in the original ordinary-shape
    # proof. All returning callees reached on that path must be accounted for.
    failures = ("18panic_bounds_check", "16slice_index_fail", "23panic_const_rem_by_zero")
    require({n for n in external if not n.endswith(failures)} == {"memcpy", "memset"},
            "new external generation dependency")
    leaves = {}
    for label, next_label, length in (("memcpy","memmove",50),("memset","__lock",196)):
        for img in (before,after):
            start, = (pc for pc,n in img.names.items() if n==label)
            end = min(pc for pc in img.names if pc>start)
            require(img.names[end]==next_label and end-start==length, "different leaf extent")
        old, new = before.primitive(label,length), after.primitive(label,length)
        equal_code(old,new)
        leaves[label] = sha256(new).hexdigest()
    # All RIP sites must retain their aliasing relation, and constants read by
    # SSE memory operands must retain their alignment modulo 16.
    pairs = {(v, after.references[k]) for k,v in before.references.items()}
    require(len({a for a,b in pairs})==len(pairs)==len({b for a,b in pairs}),
            "inconsistent static reference relocation")
    start,length,_=before.sections[".rodata"]
    require(all((a-b)%16==0 for a,b in pairs if start<=a<start+length),
            "different constant alignment")
    return entry, routines, leaves


def check(baseline, joined):
    a=Image(baseline,UNPACK_SERVICE)
    b=Image(joined,release()["native"]["elf_sha256"])
    entry,routines,leaves=reachable(a,b)
    reset_slot=b.references[entry,0x39]
    require(b.names[b.slots[reset_slot]]=="memset","different generator reset relocation")
    # A same-width indirect call to a different leaf must fail the transfer.
    original=b.slots[reset_slot]
    b.slots[reset_slot]=next(pc for pc,n in b.names.items() if n=="memcpy")
    try:
        reachable(a,b)
    except ValueError as exc:
        require(str(exc)=="linked instruction, reference, or target differs","wrong mutation rejection")
    else:
        raise ValueError("accepted a changed reset target")
    finally:
        b.slots[reset_slot]=original
    # Re-run the original generator caller, reset, step and kernel proofs
    # before transferring the checked ordinary path.
    with redirect_stdout(sys.stderr):
        coef=check_current(a,solver_path())["complete_step"]
    code=instructions(baseline,entry,"T")
    caller=generator_caller_count(a,code)
    generator_wipes(b,instructions(joined,entry,"T"))
    worker=instructions(joined,b.names[0x1d8c0],"t")
    init_call,branch,valid_fp,establish,generate=worker_guard(joined,check_decode=True)
    require((init_call,branch,generate)==(0x1d954,0x1d95b,0x1d9d4),
            "different joined worker initializer")
    # After the ordinary control-word round trip, there is no request-dependent
    # branch between the successful FP test and generator entry. The decoded
    # validity byte is stored for use after generation.
    sites=[(pc,asm) for pc,(_,asm) in sorted(worker.items()) if worker[branch][0]<=pc<generate]
    require(all(not asm.startswith(("j","ret","syscall","ud2")) for _,asm in sites),
            "worker can bypass generation after initializing")
    require([(pc,asm) for pc,asm in sites if asm.startswith("call")]==
            [(0x1d9a4,"call *%r14"),(0x1d9b4,worker[0x1d9b4][1])],
            "unexpected pre-generation calls")
    require(b.names[indirect_target(b,worker[0x1d9b4])].endswith("7v3_wire14decode_request"),
            "different reached decoder")
    lea=worker[0x1d993]
    require(lea[1]=="lea 0x94752(%rip),%r14" and b.names[lea[0]+0x94752]=="memset",
            "different preparation fill")
    block(worker,0x1d9be,"lea 0x28(%rsp),%rdi\nmov %r12,%rsi\nmov %rbp,%rdx\n"
                        "mov %rax,%rcx\nmov 0x38(%rsp),%r8\nmov %r13,%r9")
    require(indirect_target(b,worker[0x1d9d4])==b.entries[entry] and
            worker[0x1d9d4][0]==0x1d9da, "worker does not call the checked generator")
    layout=placement(a,b)
    residues={k:layout[k] for k in ("scratch_mod_16","cache_mod_16","logits_mod_16")}
    require(tuple(residues.values())==(8,0,0),"generator price class differs")
    rounds=262
    history=coef["per_history_token"]*rounds*(rounds+1)//2
    ordinary=caller+rounds*coef["buffer_unaligned"]+history+3*14+2*22
    require(ordinary==2_015_148_178_841,"different generator total")
    return dict(baseline_sha256=UNPACK_SERVICE,joined_sha256=release()["native"]["elf_sha256"],
                prior_entry=a.entries[entry],joined_entry=b.entries[entry],worker_call=generate,fp_initialize=establish,fp_check=valid_fp,caller=caller,
                layout=residues,routines=routines,leaves=leaves,step=coef,rounds=rounds,ordinary_complete=ordinary)


def check_credit(verus):
    root=Path(__file__).resolve().parent
    name="joined_generation_credit.rs"
    flags=[str(verus),"--crate-type","lib","--no-cheating","--triggers-mode","silent"]
    with TemporaryDirectory() as tmp:
        stage=Path(tmp)
        for file in ("joined_service_cut.rs","joined_unsigned_credit.rs","generate_instruction_count.rs",name):
            (stage/file).write_bytes((root/file).read_bytes())
        subprocess.run([*flags,name],cwd=stage,check=True,stdout=sys.stderr)
        source=(stage/name).read_text()
        for original,changed,failures in (
            ("e[completed]==cut::Event::EndGenerate,","",("assertion failed","postcondition not satisfied")),
            ("q.closed && q.slot==Slot::Empty && n==",
             "q.closed && (q.slot==Slot::Empty || q.slot==Slot::Queued) && n==",
             ("assertion failed","postcondition not satisfied")),
            ("forall|i:int| 0<=i<early ==> #[trigger] e[i]!=cut::Event::AuthenticatedJob,",
             "",("precondition not satisfied",)),
        ):
            require(source.count(original)==1,"missing joined-credit mutation")
            (stage/name).write_text(source.replace(original,changed))
            result=subprocess.run([*flags,name],cwd=stage,capture_output=True,text=True)
            diagnostic=result.stderr+result.stdout
            require(result.returncode!=0 and any(failure in diagnostic for failure in failures)
                    and "verification results::" in diagnostic, "joined credit control was not rejected")

        (stage/name).write_text(source)
        unsigned=stage/"joined_unsigned_credit.rs"
        original=unsigned.read_text()
        for valid,invalid in (("&&& completed ==> b.model==","&&& (completed || skip) ==> b.model=="),
                              ("b.model+residual(e,lo,hi)","b.model")):
            require(original.count(valid)==1,"missing unsigned credit control")
            unsigned.write_text(original.replace(valid,invalid))
            result=subprocess.run([*flags,name],cwd=stage,capture_output=True,text=True)
            diagnostic=result.stderr+result.stdout
            require(result.returncode!=0 and "postcondition not satisfied" in diagnostic
                    and "verification results::" in diagnostic,"unsigned credit control was not rejected")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("baseline",type=Path)
    cli.add_argument("joined",type=Path)
    cli.add_argument("--verus",type=Path,help="also verify native receipt credit and negative controls")
    args=cli.parse_args()
    if args.verus is not None:
        check_credit(args.verus.resolve())
    print(json.dumps(check(args.baseline,args.joined),indent=2,sort_keys=True))
