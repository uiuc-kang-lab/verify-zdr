"""Check the stopped literal observer, the original scheduler and matching public read returns."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from native import require


HERE = Path(__file__).resolve().parent
LITERAL = "proof/observed-full-byte-driver/evidence.json"
SOCKET = "proof/native-partial-handshake-stop/evidence.json"
INGRESS = "proof/model-decoder/second_flight_ingress_evidence.json"
PINS = {
    LITERAL:"6025bbcfec1ab54c5e19533780011c578461bea15e487e0293b7eaf4e89df38e",
    SOCKET:"f4cfedd36011593aaa2ed29714e9180066b272bef6e796586e8b61db1a32af10",
    INGRESS:"514166ee0f0e7ea465e8fa4f4f723858f1881d4273a5dac2bb511678dd6c78d6",
}
CONTROLS = (
    ("charge_unseen_tail","stopped","data.is_prefix_of(reference)","(data == reference)"),
    ("hide_read_payload","stopped","Some(event(reference.subrange(offset,offset + count)).token)",
     "Some(event(Seq::empty()).token)"),
    ("mark_owner_eof_as_global_terminal","eof_visible","terminal: false","terminal: true"),
    ("borrow_a_foreign_reference","counted","==> legal(w(l[i].0))","==> true"),
    ("advance_an_extra_byte","on_return","self.consumed+=n;","self.consumed+=n+1;"),
    ("turn_eof_into_pending","on_return","self.eof=n==0;","self.eof=false;"),
    ("use_body_demand_in_header","predict","let demand=if offset<4 {4-offset} else {52-offset};","let demand=52-offset;"),
)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def load(key, path):
    sys.path.insert(0,str(path.parent))
    spec = importlib.util.spec_from_file_location(key,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def pinned(root, verus, images, tools):
    result = {}
    for name, pin in PINS.items():
        path = root/name
        require(digest(path)==pin, "changed "+name)
        result[name] = data = json.loads(path.read_bytes())
        for key in ("inputs_sha256","parents_sha256","source_inputs_sha256"):
            for source, expected in data.get(key,{}).items():
                require(digest(root/source)==expected,"changed source "+source)
    socket = result[SOCKET]
    for n,h in socket["tools_sha256"].items():
        require(digest(verus.parent/n)==h,"different verifier "+n)
    require({n:digest(p) for n,p in tools.items()}==socket["native_tools_sha256"],"different native tools")
    require(digest(images["client"])==socket["client_sha256"]==result[INGRESS]["client_elf_sha256"],"different client")
    for profile in ("original","framed"):
        require(digest(images[profile])==result[INGRESS]["services"][profile]["elf_sha256"]==
                result[LITERAL]["native_image_roles"][profile]["service_sha256"],"different responder "+profile)
    return result


def run(args, work, ok=True):
    p = subprocess.run(args,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=360)
    if ok:
        require(p.returncode==0,p.stdout)
    return p


def strict(args, entry, work):
    result = run([*args,"--no-cheating",entry],work)
    match = re.search(r"^verification results:: (\d+) verified, 0 errors$", result.stdout, re.M)
    require(match and "partial verification" not in result.stdout,result.stdout)
    return int(match[1])


def stage(root, work, verus, records):
    before = load("original_literal_checker",(root/LITERAL).with_name("check.py"))
    data = before.parents(root,verus)
    entry,_ = before.stage_light(root, work, verus, data)
    require(digest(entry)==records[LITERAL]["staged_executable_sha256"],"changed full-byte executable stage")
    entry.with_name("fragment_driver.rs").write_bytes((HERE/"fragment.rs").read_bytes())
    with entry.open("a") as f:
        f.write('\ninclude!("fragment_driver.rs");\n')
    cursor = load("socket_cursor_stage",(root/SOCKET).with_name("cursor_stage.py"))
    scheduler = cursor.stage(root,work/"source")
    for name,pin in records[SOCKET]["staged_sha256"].items():
        require(digest(scheduler.with_name(name))==pin,"changed scheduler stage "+name)
    return entry,scheduler


def controls(flags, entry, work):
    path = entry.with_name("fragment_driver.rs")
    baseline = path.read_text()
    result = {}
    for key,fn,before,after in CONTROLS:
        require(baseline.count(before)==1,"ambiguous mutation "+key)
        path.write_text(baseline.replace(before,after))
        try:
            out = run([*flags,"--verify-only-module","fragment_driver","--verify-function","*"+fn,entry],work,False)
        finally:
            path.write_text(baseline)
        diag = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied|possible arithmetic underflow/overflow)",out.stdout,re.M)
        require(out.returncode and diag and path.name+":" in out.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",out.stdout)
                and not re.search("timeout|resource limit|internal error|error\\[E",out.stdout,re.I),key+"\n"+out.stdout)
        result[key] = {"method":fn,"diagnostic":diag[1]}
    return result


def build(root, work, verus, images, tools):
    records = pinned(root,verus,images,tools)
    entry,scheduler = stage(root,work,verus,records)
    flags = [verus,"--num-threads","1","--triggers-mode","silent","--rlimit","60","--crate-type","lib"]
    compiled = ["--edition","2021","-L","dependency="+str(verus.parent)]
    strict([*flags,"--edition","2021","--crate-name","socket_fragments","--out-dir",work,"--compile"],entry,work)
    scheduler_count = strict(flags,scheduler,work)
    require(scheduler_count==records[SOCKET]["strict_verus"],"different scheduler obligations")
    run(["rustc",*compiled,"--extern","socket_fragments="+str(work/"libsocket_fragments.rlib"),
         "-o",work/"observer",HERE/"runner.rs"],work)
    run(["rustc",*compiled,"--crate-type","rlib","--crate-name","application_scheduler","--out-dir",work,
         "--extern","vstd="+str(verus.parent/"libvstd.rlib"),scheduler],work)
    run(["rustc",*compiled,"--extern","vstd="+str(verus.parent/"libvstd.rlib"),"--extern",
         "application_scheduler="+str(work/"libapplication_scheduler.rlib"),"-o",work/"scheduler",
         (root/SOCKET).with_name("runtime.rs")],work)
    native_inputs={"root":root,"work":work,"images":images,"tools":tools,"parent":records[SOCKET],
                   "source":work/"scheduler","runner":work/"observer"}
    process=subprocess.run([sys.executable,"-B",HERE/"native.py"],input=json.dumps(native_inputs,default=str),
                           text=True,capture_output=True,timeout=420)
    require(process.returncode==0,process.stderr)
    profiles=json.loads(process.stdout)
    negative = controls(flags,entry,work)
    detail=run([*flags,"--verify-only-module","fragment_driver",entry],work)
    subset=re.search(r"^verification results:: (\d+) verified, 0 errors \(partial verification",detail.stdout,re.M)
    require(subset,"missing count for the new module")
    return certificate(records,entry,images,scheduler_count,int(subset[1]),profiles,negative)


def certificate(records,entry,images,scheduler_count,fragment_count,profiles,negative):
    return {
        "schema":"stopped-native-fragment-driver-v1",
        "source_revision":"86d0e6e399c220f20587f1c726e7d7534bd7c314",
        "parents_sha256":PINS,
        "inputs_sha256":{"proof/stopped-native-fragment-driver/"+n:digest(HERE/n) for n in
                         ("README.md","fragment.rs","runner.rs","native.py","check.py")},
        "staged_entry_sha256":digest(entry),
        "images":{n:digest(p) for n,p in images.items()},
        "tools_sha256":records[SOCKET]["tools_sha256"],"native_tools_sha256":records[SOCKET]["native_tools_sha256"],
        "game_sha256":records[SOCKET]["game_sha256"],
        "strict_literal_and_fragment":True,"fragment_module_verified":fragment_count,
        "literal_parent_obligations":records[LITERAL]["strict_executable"],"strict_scheduler":scheduler_count,
        "semantic_controls":negative,"native":profiles,
        "scope":{"phase":"client second-flight positive-demand reads","first":"fragment_driver::stopped",
                 "application_error":"literal_observation::errors","mass":"fragment_driver::counted",
                 "public_cursor":"fragment_driver::Cursor::on_return","on_eof":"addressed returned zero",
                 "pending_emits":0,"global_terminal_on_eof":False,
                 "same_row_fragment_shape_required":True,"external_feedback_law":None,"production_probability":None},
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    for arg in ("client","original","framed","clang","lld","qemu"):
        parser.add_argument("--"+arg,type=Path,required=True)
    parser.add_argument("--check",action="store_true")
    a=parser.parse_args()
    if a.verus is None:
        parser.error("source scripts/env.sh or pass --verus")
    images={k:getattr(a,k).resolve() for k in ("client","original","framed")}
    tools={k:getattr(a,k).resolve() for k in ("clang","lld","qemu")}
    with tempfile.TemporaryDirectory(prefix="stopped-reader-") as tmp:
        doc=build(a.sources.resolve(),Path(tmp),a.verus.resolve(),images,tools)
    printed=(json.dumps(doc,sort_keys=True,indent=2)+"\n").encode()
    if a.check:
        require(printed==(HERE/"evidence.json").read_bytes(),"different fragment certificate")
        print("Verified",sha256(printed).hexdigest())
    else:
        sys.stdout.buffer.write(printed)


if __name__=="__main__":
    main()
