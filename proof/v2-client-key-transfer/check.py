"""Bind the finite-run relocation theorem to both measured AArch64 setter CFGs."""
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM, __version__ as decoder_version

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/v2-client-public-key"
STATIC = ROOT / "experiments/static-sha256"
spec = importlib.util.spec_from_file_location("client_key", PARENT / "check.py")
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
native = parent.rng.rng
ENTRY = 0x514258
COPY = 0x56c2f0
COPY_LEN = 396
ARITH = 0x517d04
ALU = set("""adc add adds and bfi bfxil bit bsl cinc cmn cmp cset dup eor ext extr fmov
ldp ldr ldrb ldur ldurb lsl lsr madd mov movi movk mul neg orr sbfx stp str strb stur
sturb sub subs sxtb ubfx umaddl umulh usra zip1""".split())

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def move(pc):
    return pc + 32 if COPY <= pc < COPY + COPY_LEN else pc

def target(word, bits, shift, pc):
    imm = (word >> shift) & ((1 << bits)-1)
    signed = (imm ^ (1 << (bits-1))) - (1 << (bits-1))
    return pc + 4*signed

def node(ins):
    """Canonical operands for the five Verus Op cases, with actual absolute PCs."""
    pc, name, args = ins.address, ins.mnemonic, ins.op_str
    w = int.from_bytes(ins.bytes, "little")
    if name == "ret":
        require(w == 0xd65f03c0, "return must read LR")
        return ("Ret",)
    if name in ("b","bl"):
        require(w >> 26 == (0x25 if name == "bl" else 5), "branch opcode")
        dest = target(w,26,0,pc)
        require(args == f"#{dest:#x}", "direct branch target")
        return ("Call",dest,pc+4) if name=="bl" else ("Jump",dest)
    if name.startswith(("b.","cb","tb")):
        if w & 0xff000010 == 0x54000000:
            bits = 19
        elif w & 0x7e000000 == 0x34000000:
            bits = 19
        else:
            require(w & 0x7e000000 == 0x36000000, "conditional opcode")
            bits = 14
        dest = target(w,bits,5,pc)
        require(args.split("#")[-1] == hex(dest), "conditional target")
        return ("Cond", w & ~(((1<<bits)-1)<<5),dest,pc+4)
    if name == "adrp":
        require(w & 0x9f000000 == 0x90000000,"ADRP opcode")
        return ("Data",w,pc,pc+4)
    require(name in ALU, f"unqualified instruction at {pc:#x}: {name}")
    if name.startswith(("ld","st")):
        require("[" in args, "PC-relative or non-register memory operand")
    return ("Data",w,0,pc+4)

def successors(row):
    kind = row[0]
    if kind == "Ret": return ()
    if kind == "Cond": return row[2:]
    if kind == "Call": return row[1:]
    return (row[-1],)

def translated(row):
    kind = row[0]
    if kind == "Ret": return row
    if kind == "Cond": return (kind,row[1],move(row[2]),move(row[3]))
    if kind == "Call": return (kind,move(row[1]),row[2])
    return (*row[:-1],move(row[-1]))

def inspect(old, new, layout):
    ref = json.loads((STATIC/"client-fixed-images.json").read_bytes())
    linked_bytes = native.integration.native.elf._linked_data
    op = Cs(CS_ARCH_ARM64,CS_MODE_ARM)
    images = [{},{}]
    for label, start, n in [("setter",ENTRY,256),("arithmetic",ARITH,ref["text"]["bytes"]),("copy",COPY,COPY_LEN)]:
        for i, data in enumerate((old,new)):
            base = start if not i else move(start)
            code = linked_bytes(data,base,n,5)
            if label=="arithmetic" and i==0: require(sha(code)==ref["text"]["sha256"],"archived arithmetic")
            if label=="copy": require(sha(code)==layout["client_memcpy"]["sha256"],"copy")
            rows = list(op.disasm(code,base))
            require(len(rows)*4==n and all(r.address==base+4*j for j,r in enumerate(rows)),"decode coverage")
            images[i].update((r.address,r) for r in rows)
    for name in ["choice","tables"]:
        r = ref[name]
        for data in [old,new]:
            require(sha(linked_bytes(data,int(r["pc"],16),r["bytes"],4))==r["sha256"],"changed constant "+name)
    todo=[ENTRY]
    certificate={}
    counts=Counter()
    for image,pc in zip(images,[ENTRY,ENTRY]):
        require([image[pc+i].mnemonic+" "+image[pc+i].op_str for i in (0x14,0x18,0x1c)]==
                ["cmp x2, #0x21","stp q0, q0, [sp]","b.hs #0x514340"],"length guard")
    while todo:
        pc=todo.pop()
        if pc in certificate: continue
        left=node(images[0][pc])
        right=node(images[1][move(pc)])
        require(translated(left)==right, f"incompatible transition at {pc:#x}")
        if left[0]=="Call":
            require(move(left[2])==left[2], "call would save a shifted return address")
        certificate[pc]=(left,right)
        counts[left[0]]+=1
        # Length 32 at the setter ABI entry makes only this edge infeasible.
        todo.extend([pc+4] if pc==ENTRY+0x1c else successors(left))
    changed=[hex(pc) for pc in sorted(certificate) if images[0][pc].bytes!=images[1][move(pc)].bytes]
    require(changed==["0x514280","0x519950"],"different reachable relocations")
    copies=[hex(pc) for pc,(row,_) in certificate.items() if row[0]=="Call" and row[1]==COPY]
    require(set(copies)==set(changed),"different dynamic memcpy ingress")
    # Feed a genuine wrong branch and wrong LR through the same row predicate.
    for label, pc, mutant in [("call destination",ENTRY+0x28,("Call",move(COPY)+4,ENTRY+0x2c)),
                              ("link value",ENTRY+0x28,("Call",move(COPY),ENTRY+0x30))]:
        require(translated(certificate[pc][0])!=mutant, "accepted "+label)
    rows = [(hex(p),hex(move(p)),l,r) for p,(l,r) in sorted(certificate.items())]
    return {"instructions":len(rows),"classes":dict(sorted(counts.items())),"changed_reachable":changed,
            "copy_instructions":sum(move(p)!=p for p in certificate),"normalized_rows_sha256":sha(json.dumps(rows).encode()),
            "fixed_lookup_data_bytes":ref["choice"]["bytes"]+ref["tables"]["bytes"]}

def verify():
    receipt=json.loads((PARENT/"evidence.json").read_bytes())
    for k,v in receipt["inputs_sha256"].items():
        require(sha((ROOT/k).read_bytes())==v,"prior dependency "+k)
    stock=ROOT/"target/original-first-release/unsigned-inputs/nitro-client"
    revised=ROOT/"target/v2-arm64/cargo/aarch64-unknown-linux-musl/release/nitro-client"
    standard_file=STATIC/"client-standard-writer-evidence.json"
    standard=json.loads(standard_file.read_bytes())
    term="CLIENT_WRITER_NATIVE_FIXED_BASE_RULE"
    article=STATIC/"client_writer_standard_return.ml"
    require(standard["elf_sha256"]==receipt["stock_elf_sha256"] and
            standard["repository_inputs"][str(article.relative_to(ROOT))]==sha(article.read_bytes()) and
            standard["native_return_evidence_sha256"]==sha((STATIC/"client-complete-writer-evidence.json").read_bytes()),
            "archived standard-writer receipt")
    verifier=Path(os.environ["ZDR_VERUS"])
    tools=json.loads((ROOT/"proof/response-header-choice/evidence.json").read_bytes())["tools_sha256"]
    for name,v in tools.items():
        require(sha((verifier.parent/name).read_bytes())==v,"tool "+name)
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        layout, _=parent.layout_and_table(stock,revised,work)
        require(layout==receipt["layout"],"method layout drift")
        result=inspect(stock.read_bytes(),revised.read_bytes(),layout)
        source=(HERE/"transfer.rs").read_text()
        module=work/"transfer.rs"
        def check(text):
            module.write_text(text)
            return subprocess.run([verifier,"--crate-type","lib","--no-cheating","--num-threads","1",
                "--out-dir",work,module],capture_output=True,text=True,timeout=60)
        good=check(source)
        require(good.returncode==0 and "4 verified, 0 errors" in good.stdout,good.stdout+good.stderr)
        marker="Op::Call(d,l)=>Op::Call(f(d),l)"
        require(source.count(marker)==1,"mutation marker")
        bad=check(source.replace(marker,"Op::Call(d,l)=>Op::Call(f(d),l+4)"))
        require(bad.returncode==1 and "assertion failed" in bad.stderr and "1 errors" in bad.stdout,
                "unsound relocation survived: "+bad.stdout+bad.stderr)
    pins=[HERE/"check.py",HERE/"transfer.rs",PARENT/"evidence.json",STATIC/"client-fixed-images.json",
          ROOT/"proof/response-header-choice/evidence.json", standard_file, article, STATIC/"client-complete-writer-evidence.json"]
    result.update({"strict_verus_bodies":4,"archived_fixed_base_statement_sha256":standard["statement_sha256"][term],"negative_controls":["wrong call target","wrong concrete LR","universal link preservation"],
        "stock_sha256":receipt["stock_elf_sha256"],"revised_sha256":receipt["revised_elf_sha256"],
        "decoder_version":decoder_version,"inputs_sha256":{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in pins}})
    return result

if __name__=="__main__":
    print(json.dumps(verify(),indent=2,sort_keys=True))
