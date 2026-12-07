"""Replay the common online executable against both original issuer/packet populations."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from midpoint_examples import exercise

HERE = Path(__file__).resolve().parent
ARTICLE = "proof/shared-online-application-driver"
PACKET = "proof/issuer-packet-application-bound/evidence.json"
ONLINE = "proof/online-application-prefix-driver/evidence.json"
PINS = {PACKET: "ff6a0946417dcdedeabf57fc55a46ab73cece210a1b55745d71549a1eb4cb66e", ONLINE: "7f334154fe001caa869a22f7bf81519f5555733627813fca66082733cf1c7893"}
ONLINE_FILES = ("driver.rs", "law.rs", "entropy.rs")
SOURCES = ("common.rs", "distance.rs", "driver_application.rs")
CONTROLS = (
    ("lose_existing_public_observation", "common.rs", "common_driver", "observe",
     "(prefix,out)", "(Vec::new(),out)", "postcondition"),
    ("drop_half_the_reference_budget", "distance.rs", "midpoint_distance", "side",
     "(n-discard)*(2*issuer+a*middle)+2*(a*w)*discard", "(n-discard)*(2*issuer)+2*(a*w)*discard", "postcondition"),
    ("drop_initializer_rejection", "common.rs", "common_driver", "mixture",
     "(n/mass)*z+(n%mass)*(if missing {1nat}else{0nat})", "(n/mass)*z", "postcondition"),
    ("assume_uncalibrated_table", "common.rs", "common_driver", "mixture",
     "ap::branching::shared_next(base,l+r,(),rule,s,branching_root::longest(base)+1)",
     "true", "precondition"),
    ("replace_the_joint_reference", "driver_application.rs", "shared_application", "shared",
     "supported(program.table(),base,l.wordlaw(rl),r.wordlaw(rr),l.ex.rule,bits)",
     "supported(program.table(),base,l.wordlaw(rl),l.wordlaw(rl),l.ex.rule,bits)", "precondition"),
)
SCOPE = {"executable":"common_driver::Driver::observe", "entry_theorem":"shared_application::shared",
         "family_theorem":"common_driver::uniform", "per_arm":"(N-j)*(2*d+A*M)+2*A*W*j",
         "per_arm_denominator":"2*A*W*N", "direct_guess_excess":"B*dL+A*B*M+A*dR",
         "direct_guess_denominator":"2*A*B*W", "initializer_words":1, "initializer_space":2**32,
         "rejection_mass":"j=(2^32 mod public_table_mass)", "max_bit_queries":"H", "max_band_probes":"H*Bmax",
         "setup":"one fixed observed public prefix per conditional fibre, preserved on rejection",
         "uniformity":"one public compiler/install before hidden inputs, arm and final test; conditional next-law calibration for every admitted pair",
         "input_law":"fresh uniform u32 independent of the common fixed flip tape",
         "output":"stopped public observation", "hidden_functionality_simulated":False,
         "efficient_deployment_compiler_proved":False, "deployment_probability":None}

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(test, message):
    if not test:
        raise ValueError(message)

def load(name, path):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def parents(root, packet, online):
    result = {}
    for key, directory in ((PACKET,packet),(ONLINE,online)):
        path = directory/"evidence.json"
        require(digest(path) == PINS[key], "changed parent "+key)
        item = json.loads(path.read_bytes())
        for rel, pin in item["inputs_sha256"].items():
            candidate = directory/Path(rel).name if str(Path(rel).parent) == str(Path(key).parent) else root/rel
            require(digest(candidate) == pin, "changed parent input "+rel)
        result[key] = item
    return result

def add_modules(entry, online):
    dest = entry.parent/"shared_online"
    dest.mkdir()
    with entry.open("a") as f:
        for directory, names in ((online, ONLINE_FILES), (HERE,SOURCES)):
            for name in names:
                shutil.copyfile(directory/name, dest/name)
                f.write(f'\ninclude!("shared_online/{name}");\n')
    return dest

def strict_command(args, entry, w, sampler):
    return [*sampler.ir.flags(w,args.verus),"--no-cheating",entry]

def joined(args, w, counts, mode="full"):
    root, packet, online = args.sources, args.packet, args.online
    tool = load("midpoint_packet_parent", packet/"check.py")
    original = tool.pins(root, args.verus)
    issuer,sampler,branch = tool.components(root)
    stage = w/"midpoint-stage"
    if stage.exists(): shutil.rmtree(stage)
    entry = tool.stage(root,stage,args.verus,original,issuer,sampler,branch)
    if mode != "dev":
        parent=parents(root,packet,online)
        require(digest(entry)==parent[PACKET]["staged_entry_sha256"], "different original issuer/packet experiment")
        require(counts[0]==parent[PACKET]["strict_prerequisites"] and counts[1]==parent[PACKET]["strict_query_driver"],
                "different compiled prerequisites")
    dest=add_modules(entry,online)
    flags=sampler.ir.flags(w,args.verus)
    if mode=="dev":
        cmd=[*flags,"--verify-only-module","shared_application",entry]
        status=subprocess.run(cmd,cwd=w)
        require(status.returncode==0,"application local proof failed")
        return
    total=tool.strict(w,args.verus,sampler,entry)
    negatives={}
    for label,file,module,fn,before,after,kind in CONTROLS:
        path=dest/file; text=path.read_text()
        require(text.count(before)==1,"ambiguous control "+label)
        path.write_text(text.replace(before,after))
        cmd=[*flags,"--verify-only-module",module,"--verify-function","*"+fn,entry]
        try:
            p=subprocess.run(cmd,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180)
        finally:
            path.write_text(text)
        match=re.search(r"^error: (precondition not satisfied|postcondition not satisfied|assertion failed)",p.stdout,re.M)
        require(p.returncode!=0 and match and file+":" in p.stdout and
                not re.search(r"error\[E|resource limit|timed out|internal error",p.stdout,re.I),
                "mutation "+label+"\n"+p.stdout)
        negatives[label]=[module+"::"+fn,match[1]]
    return total,negatives,digest(entry)

def fixture(args, w):
    packet = load("midpoint_fixture_packet",args.packet/"check.py")
    _,_,branch=packet.components(args.sources)
    leaf = w/"fixture-module"; leaf.mkdir()
    entry=branch.light_stage(args.sources,leaf,branch.parents(args.sources,args.verus))
    dest=entry.parent/"shared_online"; dest.mkdir()
    with entry.open("a") as file:
        for directory,names in ((args.online,ONLINE_FILES),(HERE,("common.rs","distance.rs","fixture_rule.rs"))):
            for name in names:
                shutil.copyfile(directory/name,dest/name)
                file.write(f'include!("shared_online/{name}");\n')
    cmd=[args.verus,"--crate-name","midpoint_public","--crate-type","lib","--edition","2021","--num-threads","1",
         "--triggers-mode","silent","--rlimit","60","--compile","--no-cheating","--out-dir",leaf,entry]
    p=subprocess.run(cmd,cwd=leaf,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=False,timeout=360)
    match=re.search(r"^verification results:: (\d+) verified, 0 errors$",p.stdout,re.M)
    require(p.returncode==0 and match and "partial verification" not in p.stdout,p.stdout)
    exe=leaf/"examples"
    subprocess.run(["rustc","--edition=2021","--extern",f"midpoint_public={leaf}/libmidpoint_public.rlib",
                    "-L",f"dependency={args.verus.parent}","-o",exe,HERE/"vectors.rs"],cwd=leaf,check=True)
    require(subprocess.check_output([exe],text=True).strip()=="verified 28 public observations","incorrect compiled observations")
    return int(match[1]),exercise()

def result(args,w,counts):
    p=parents(args.sources,args.packet,args.online)
    total,negatives,entry=joined(args,w,counts)
    light,examples=fixture(args,w)
    require(p[PACKET]["tools_sha256"]==p[ONLINE]["tools_sha256"],"parent toolchains differ")
    return dict(schema="shared-online-application-driver/v1",parents_sha256=PINS,
                inputs_sha256={ARTICLE+"/"+x:digest(HERE/x) for x in ("README.md","check.py","vectors.rs","midpoint_examples.py","fixture_rule.rs",*SOURCES)},
                tools_sha256=p[PACKET]["tools_sha256"],strict_join=total,strict_executable=light,
                strict_prerequisites=counts[0],strict_query_driver=counts[1],staged_entry_sha256=entry,
                compiled_examples=examples,semantic_controls=negatives,scope=SCOPE)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--packet",type=Path)
    parser.add_argument("--online",type=Path)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"),required="ZDR_VERUS" not in os.environ)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args();args.sources=args.sources.resolve();args.verus=args.verus.resolve()
    args.packet=(args.packet or (args.sources/PACKET).parent).resolve()
    args.online=(args.online or (args.sources/ONLINE).parent).resolve()
    parents(args.sources,args.packet,args.online)
    tool=load("midpoint_dependencies",args.packet/"check.py")
    _,sampler,_=tool.components(args.sources)
    with tempfile.TemporaryDirectory(prefix="shared-online-") as temp:
        w=Path(temp); pre=sampler.ir.parent.prior.joint.dependencies(w,args.verus); drv=sampler.ir.parent.driver(w,args.verus)
        record=result(args,w,(pre,drv))
    raw=(json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
    if args.check:
        require((HERE/"evidence.json").read_bytes()==raw,"frozen result differs")
        print("Verified",hashlib.sha256(raw).hexdigest())
    else:sys.stdout.buffer.write(raw)

if __name__=="__main__":
    main()
