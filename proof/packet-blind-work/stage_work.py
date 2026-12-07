from pathlib import Path
import json
from hashlib import sha256
import importlib.util
import sys

HERE = Path(__file__).resolve().parent
PARENT = "f2974010dea5d7cc624f474fe8049308ac7521707b442c38eae26e086bc5a468"
def digest(path):return sha256(path.read_bytes()).hexdigest()
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def scheduler(work,root):
    folder=root/"proof/packet-schedule-resources"
    raw=folder/"evidence.json"
    assert digest(raw)==PARENT
    sys.path.insert(0,str(folder))
    parent=load("size_parent_stage",folder/"stage.py")
    sys.modules["stage"]=parent
    entry=parent.stage(work,root)
    for n,h in json.loads(raw.read_bytes())["staged_sha256"].items():
        assert digest(entry.with_name(n))==h, n
    post=load("size_parent_contracts",folder/"contracts.py").post
    def effect(path,method,who,prop=""):
        post(path,method,f"crate::blind_sizes::step(old({who}).{prop}applications(),final({who}).{prop}applications())")
    lane=entry.with_name("application_lane.rs")
    for method in ("received","seal"):effect(lane,method,"sessions")
    effect(entry,"advance","sessions")
    for name in ("step","perform","perform_observed"):effect(entry,name,"self")
    effect(entry,"tick","self","machine().")
    entry.write_text(entry.read_text()+"\n"+(HERE/"schedule.rs").read_text())
    return entry


def guarded(work,root):
    import shutil
    prior=root/"proof/ideal-attestation"
    sys.path.insert(0,str(prior))
    original=load("blind_packet_environment",prior/"check_packet_environment.py")
    folder=work/"guard";folder.mkdir(exist_ok=True)
    driver=folder/"query_driver.rs"
    original.stage_driver(driver)
    with driver.open("a") as f:
        f.write("""\nverus! {impl Driver {
    pub fn will_forward(&self,ch:Input,id:usize)->(ok:bool)
      requires self.valid(), ensures ok==self.permitted(ch,id) { self.allowed(ch,id) }
}}\n""")
    text=(prior/"packet_environment.rs").read_text()
    types=text[text.index("pub struct Wire {"):text.index("pub type Plan<")]
    funcs=text[text.index("pub open spec fn bytes("):text.index("// A caller supplying the command")]
    marker="-> (out:(Action,Option<Vec<u8>>))\n    requires old(d).valid(),\n    ensures final(d).valid(),"
    assert funcs.count(marker)==1
    funcs=funcs.replace(marker,marker+"""
        out.0 matches Action::Forward(c) ==> (cmd==Command::Ask(c.channel,schedule::lane(c)) && old(d).permitted(c.channel,schedule::lane(c))),""")
    joint=(prior/"joint_game.rs").read_text()
    oracle=next(l for l in joint.splitlines() if l.startswith("pub type Oracle<"))
    env=(prior/"joint_environment.rs").read_text()
    bytes_def=next(l for l in env.splitlines() if l.startswith("pub type Bytes = "))
    # The extern alias binds the unedited packet arguments module's absolute
    # crate import. The driver's own original module lives separately.
    entry=folder/"driver_guard.rs"
    entry.write_text('extern crate self as query_driver;\n#[path="query_driver.rs"] pub mod core_driver;\n'
        +'pub use core_driver::*;\nuse vstd::prelude::*;\nuse core_driver as schedule;\n'
        +'pub mod shared_bit { use vstd::prelude::*; verus! { '+oracle+' } }\n'
        +'#[path="packet_environment_arguments.rs"] pub mod arguments;\n'
        +'use arguments::{Data,Buffers,Value,Arguments};\n#[cfg(verus_keep_ghost)] use arguments::fields;\nverus!{\n'+bytes_def+"\n"+types+funcs+"\n}\n"
        +(HERE/"guard.rs").read_text())
    shutil.copyfile(prior/"packet_environment_arguments.rs",folder/"packet_environment_arguments.rs")
    witness=(prior/"packet_environment_witness.rs").read_text()
    witness=witness.replace("use super::{bytes, PacketOracle, PacketPort, Wire};",
        "use super::{PacketPort, Wire};\n#[cfg(verus_keep_ghost)] use super::{bytes,PacketOracle};")
    (folder/"witness.rs").write_text(witness)
    with entry.open("a") as f:f.write("\npub mod witness;\n")
    return entry

def cost(work,root):
    import shutil
    prior=root/"proof/packet-blind-integrity"
    sys.path.insert(0,str(prior))
    parent=load("size_integrity_stage",prior/"check.py")
    folder=work/"cost";folder.mkdir(exist_ok=True)
    parent.stage(root,folder)
    entry=folder/"lib.rs"
    entry.write_text(entry.read_text()+"\npub mod tester_work;\n")
    shutil.copyfile(HERE/"tester_work.rs",folder/"tester_work.rs")
    return entry


def join(work,root):
    import shutil
    a=guarded(work,root)
    b=cost(work,root)
    for p in b.parent.glob("*.rs"):
        if p!=b:shutil.copyfile(p,a.parent/p.name)
    a.write_text(a.read_text()+"\n"+b.read_text()+"\n"+(HERE/"candidate_link.rs").read_text())
    return a
