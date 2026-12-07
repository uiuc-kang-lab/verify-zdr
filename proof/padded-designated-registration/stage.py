"""Stage unmodified registrations against strengthened facts about the same Noise implementation."""
from pathlib import Path
import runpy
import shutil
HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
PARENT=PROOF/"padded-interleaved-application/check.py"
def subst(text,before,after):
    if text.count(before)!=1: raise ValueError(before)
    return text.replace(before,after)
def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT))["stage"](work,native)
    paths.append(PARENT)
    files={"designation":PROOF/"padded-causal-designation/designation.rs",
           "owned_noise":PROOF.parent/"tee/boundary/src/noise_nk.rs",
           "owned_operations":PROOF/"padded-channel-operations/operations.rs",
           "peer":PROOF/"padded-corrupt-peer-callback/peer.rs",
           "registration":PROOF/"padded-corrupt-run-registration/registration.rs",
           "entry":HERE/"entry.rs"}
    for name,path in files.items():
        source=path.read_text()
        if name=="owned_noise":
            source=subst(source,"use crate::{composition::","use confined_boundary::{composition::")
            # Reuse the original primitive and secret traits so actual release backends implement the same interface.
            left=source.index("pub trait Secret {");right=source.index("pub open spec fn pad(")
            source=source[:left]+"pub use confined_boundary::noise_nk::{Primitives,Secret};\n"+source[right:]
            source=subst(source,"ensures keys.sending()==if initiator","ensures keys.receiving().len()==32,keys.sending()==if initiator")
            source=subst(source,"Some(c)=>c.session()==i.session() && c.endpoint()==Endpoint::Client","Some(c)=>!c.failed() && !c.receive_used() && c.receive_key().len()==32 && c.session()==i.session() && c.endpoint()==Endpoint::Client")
            source=subst(source,"match result {Ok(n)=>n<=final(ciphertext).len() && !old(self).failed()", "match result {Ok(n)=>!final(self).failed() && n<=final(ciphertext).len() && !old(self).failed()")
        if name=="owned_operations":
            source=subst(source,"use confined_boundary::{noise_nk::{Channel,Primitives},composition::clear,records,offer};",
                "use crate::owned_noise::{Channel,Primitives};use confined_boundary::{composition::clear,records,offer};")
            source=subst(source,"final(ch).received()==old(ch).received(),\n        ok ==>","final(ch).received()==old(ch).received(),\n        ok ==> final(ch).send_key()==old(ch).send_key() && !final(ch).failed() && final(ch).receive_used()==old(ch).receive_used() && final(ch).receive_key()==old(ch).receive_key(),\n        ok ==>")
        if name=="peer":
            source=subst(source,"use confined_boundary::{noise_nk::{Primitives,Channel},records};","use crate::owned_noise::{Primitives,Channel};use confined_boundary::records;")
            source=subst(source,"mixed as m,operations","mixed as m,owned_operations as operations")
        if name=="registration":
            source=subst(source,"use confined_boundary::noise_nk::{Channel,Primitives};","use crate::owned_noise::{Channel,Primitives};")
        if name=="registration":
            source+="\nverus!{pub proof fn seat_owner<P:Primitives>(r:Enrollment<P>) ensures r.seat().owner()==r.owner(), {}}\n"
        lib.with_name(name+".rs").write_text(source)
    with lib.open("a") as out:
        for name in files:out.write(f"pub mod {name};\n")
    return lib,[*paths,*files.values(),HERE/"stage.py"]
