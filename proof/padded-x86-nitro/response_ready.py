"""Prove exact progress of the public response dispatcher on a fresh Noise channel."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RANK = HERE.parent/"padded-rank-joint-law/check.py"
FRESH = "!old(self).failed() && !old(self).send_used()"
PREPARED = """&&& prepare ==> (final(self).state() is Buffered) ==
                    (!old(self).transport().failed() && !old(self).transport().send_used())"""
# Only specification text is added to the two existing method contracts and
# loop invariants. The executable bodies are shared with the ordinary build.
PUBLIC = """
pub open spec fn phase_at(worker:usize,xs:Seq<(usize,usize)>)->Phase decreases xs.len(){
    if xs.len()==0 {Phase::Waiting} else {
        let before=phase_at(worker,xs.drop_last());let (owner,pc)=xs.last();
        if worker!=owner {before} else {match before{
            Phase::Waiting if pc==ENTER_RECORD=>Phase::InRecord,
            Phase::InRecord if pc==BEFORE_SEAL=>Phase::Buffered,
            Phase::Buffered if pc==BEFORE_WRITE=>Phase::Closed,
            _=>before,
        }}
    }
}
"""


def insert(source,anchor,addition):
    if source.count(anchor)!=1:
        raise ValueError("ambiguous qualification anchor: "+anchor)
    return source.replace(anchor,addition+anchor)


def qualify(work):
    rank=runpy.run_path(str(RANK))
    driver=rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native=rank["load"]("roster_driver",rank["ROSTER_BUILD"])
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    sha=rank["sha"]
    src=ROOT/"tee/boundary/src"
    qualified=work/"src"
    shutil.copytree(src,qualified)
    noise=qualified/"noise_nk.rs"
    anchor="final(self).seal_calls()==old(self).seal_calls()+1,final(self).open_calls()==old(self).open_calls(),"
    noise.write_text(insert(noise.read_text(),anchor,
        f"({FRESH} && plaintext.len()<=65519 && old(ciphertext).len()>=plaintext.len()+16) ==> result==Ok((plaintext.len()+16) as usize),\n            "))
    actor=work/"response_dispatch.rs"
    source=(HERE/actor.name).read_text()
    source=insert(source,"pub struct Response",PUBLIC)
    source=insert(source,"&&& !prepare ==> ",PREPARED+"\n                ")
    pre="!old(self).transport().failed() && !old(self).transport().send_used()"
    source=insert(source,"        ensures final(self).valid(),final(self).owner()==old(self).owner(),\n            final(self).expected()",f"            {pre},\n")
    source=insert(source,"\n            written.is_none() ==>","\n            final(self).state()==phase_at(old(self).owner(),notices@),\n            written.is_some()==(final(self).state() is Closed),\n")
    source=insert(source,"                self.transport().seal_calls()<=",
        """                self.state()==phase_at(self.owner(),notices@.take(i as int)),
                written.is_some()==(self.state() is Closed),
                self.state() is Waiting || self.state() is InRecord ==> !self.transport().failed() && !self.transport().send_used(),
""")
    source=insert(source,"            let result=self.observe",
        """            proof{
                let prefix=notices@.take(i as int+1);
                assert(prefix.drop_last() =~= notices@.take(i as int));
                assert(prefix.last()==notices[i as int]);
            }
""")
    source=insert(source,"        written\n    }","        proof{assert(notices@.take(i as int) =~= notices@); }\n")
    actor.write_text(source)
    boundary=work/"boundary"
    boundary.mkdir()
    flags=[verus,"--crate-type","lib","--edition=2021","--triggers-mode","silent","--rlimit","100","--num-threads","3"]
    boundary_count=driver.strict([*flags,"--crate-name","confined_boundary","--no-cheating","--compile",
            "--export",boundary/"confined_boundary.vir","--out-dir",boundary,qualified/"lib.rs"],boundary)
    roster,closure=native.exports(work,boundary,verus)
    args=[*flags,*native.import_flags(roster,boundary)]
    actor_count=driver.strict([*args,"--no-cheating","--compile",actor],work)
    # A valid counterexample is a fresh worker stopped after successful preparation.
    actor.write_text(source.replace("if pc==BEFORE_SEAL=>Phase::Buffered","if pc==BEFORE_SEAL=>Phase::Closed"))
    code,log=driver.run([*args,"--verify-function","Response::replay","--verify-root",actor],work)
    if code!=1 or not re.search(r"^error: (invariant not satisfied|assertion failed|postcondition not satisfied)",log,re.M):
        raise ValueError("missed preparation control\n"+log[-3000:])
    actor.write_text(source)
    return {"toolchain":rank["tools_identity"](verus),"verified":{"boundary":boundary_count,**closure["verified"],"actuator":actor_count},
            "controls":["classify_successful_preparation_as_closed"],"flags":["--no-cheating","--compile"],
            "staged_sha256":{"noise_nk.rs":sha(noise),"response_dispatch.rs":sha(actor)},
            "inputs_sha256":{**closure["inputs_sha256"],**{str(p.relative_to(ROOT)):sha(p) for p in
                [*src.glob("*.rs"),HERE/actor.name,Path(__file__).resolve(),RANK,rank["ROSTER_BUILD"],rank["BOUNDARY_CHECK"]]}}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(qualify(Path(directory)),indent=2,sort_keys=True))
