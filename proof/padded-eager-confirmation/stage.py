"""Stage the exact-fill receive proof and extend both worlds' Confirm rule."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
EAGER = PROOF / "padded-eager-simulator"
DELIVERY = PROOF / "padded-eager-delivery"


def stage(work, native):
    parent = runpy.run_path(str(EAGER / "check.py"))
    retry = runpy.run_path(str(PROOF / "padded-retry-application/check.py"))
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    lib, inputs = retry["stage"](work, parent, rank, vars(native))
    section = parent["section"]
    once = parent["replace_once"]
    source = (HERE / "confirmation.rs").read_text()
    network = (PROOF / "padded-joint-schedule/network_ideal.rs").read_text()
    proposer = section(network, "pub open spec fn propose", "pub open spec fn related")
    proposer = once(proposer, "i::plan::<D>(idx,m.0,cmd)", "plan::<D>(idx,m.0,cmd)")
    source = once(source, "// ORIGINAL_IDEAL_WORLD", proposer)
    original = (EAGER / "eager.rs").read_text()
    histories = original[original.index("pub open spec fn missed"):original.rindex("\n}")]
    if histories.count("order::world::<D>()") != 3:
        raise ValueError("changed history comparison")
    # Use the same adaptive walk and first-mismatch proof with the new world pair.
    source = once(source, "// ORIGINAL_HISTORY_COMPARISON", histories.replace("order::world::<D>()", "source_world::<D>()"))
    lib.with_name("confirmation.rs").write_text(source)
    bound = lib.with_name("advantage.rs").read_text()
    if "order::world::<D>()" not in bound or "eager::world" not in bound:
        raise ValueError("changed source or ideal application endpoint")
    bound = bound.replace("order::world::<D>()", "crate::confirmation::source_world::<D>()").replace("eager::", "crate::confirmation::")
    lib.with_name("confirmed_bound.rs").write_text(bound)
    retry_file = lib.with_name("retry.rs")
    # The bounded retry law and failed-tape counts keep their original terms.
    retry_source = retry_file.read_text()
    if "advantage::application::<" not in retry_source:
        raise ValueError("changed bounded retry application")
    retry_file.write_text(retry_source.replace("order::world", "crate::confirmation::source_world")
                          .replace("advantage::", "crate::confirmed_bound::")
                          .replace("eager::", "crate::confirmation::"))
    original_delivery = DELIVERY / "delivery.rs"
    lib.with_name("source_delivery.rs").write_text(original_delivery.read_text()+'\n#[path="native_confirm.rs"] pub mod native_confirm;\n')
    shutil.copyfile(HERE / "native_confirm.rs", lib.with_name("native_confirm.rs"))
    with lib.open("a") as file:
        file.write("pub mod source_delivery;pub mod confirmation;pub mod confirmed_bound;\n")
    return lib, [*inputs, original_delivery, HERE / "confirmation.rs", HERE / "native_confirm.rs", HERE / "stage.py"]


def source_observation(lib):
    """Expose the existing bounded receipt-read observation on the VM2 capability."""
    helpers = runpy.run_path(str(PROOF / "padded-receipt-read/stage.py"))
    once = helpers["replace_once"]
    obs = PROOF / "padded-receipt-read/observation.rs"
    receipt = lib.with_name("receipt.rs")
    text = receipt.read_text()
    anchor = "pub fn confirm<I:Io,D:Hash>"
    text = once(text, anchor, obs.read_text() + "\n" + anchor)
    anchor = "        ok ==> final(io).received()"
    text = once(text, anchor, "        observation(old(io).received(),final(io).received(),D::digest(wire@.skip(4))@,ok),\n"+anchor)
    text = once(text,"let n=match effects::read_frame(io,&mut received,32)",
                "let result=effects::read_frame(io,&mut received,32);\n"
                "    proof {observe(old(io).received(),io.received(),D::digest(wire@.skip(4))@,result,received@);}\n"
                "    let n=match result")
    receipt.write_text(text)
    capability = lib.with_name("socket_completion.rs")
    anchor = "            out.0 ==> self.eligible()"
    capability.write_text(once(capability.read_text(),anchor,
        "            self.eligible() ==> crate::receipt::observation(self.sockets().1.received(),out.1.received(),D::digest(self.frame().skip(4))@,out.0),\n"+anchor))
    return [obs, PROOF/"padded-receipt-read/stage.py"]
