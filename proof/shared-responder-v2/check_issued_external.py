#!/usr/bin/env python3
"""Replay the V2 released-session handoff to the enrolled external grant."""
import json
import os
from pathlib import Path
import tempfile

import check_wire_origin as wire
from check_retained_wire import ROOT, base, command, source_tree
import check_external_continuation as enrolled

HERE = wire.HERE
REPLIES = HERE/"wire-origin-evidence.json"
PREDECESSOR = enrolled.HERE/"external_continuation_evidence.json"
ARTICLE = HERE/"issued_external.rs.in"
EPOCH = HERE/"issued_epoch.rs.in"
FIXTURE = HERE/"issued_external_vectors.rs"
ROSTER_FIXTURE = enrolled.HERE/"external_continuation_vectors.rs"
CONTROLS = {
    "ignore_configuration_digest": ("if !confined_boundary::same_digest(&config,&offer.deployment[3])", "if false"),
    "bind_challenge_as_key": ("preimage::binding(challenge,&offer.key,&deployment)", "preimage::binding(challenge,challenge,&deployment)"),
    "withhold_eligible_reply": ("let mut retained=Vec::new();retained.extend_from_slice(&encrypted);",
                                "if record.len()==20 {return None;} let mut retained=Vec::new();retained.extend_from_slice(&encrypted);"),
    "bind_to_epoch_zero": ("ticket.bind(assignment.context)?", "ticket.bind(0)?"),
    "copy_tag_from_other_flight": ("tag.copy_from_slice(&m.second[32..]);", "tag.copy_from_slice(&m.first[32..]);"),
    "reverse_transport_keys": ("receive: m.receive, send: m.send", "receive: m.send, send: m.receive"),
}


def receipt(path, digest):
    if base.sha(path) != digest:
        raise ValueError(f"unexpected parent {path.name}")
    data = json.loads(path.read_bytes())
    hashes = data.get("inputs_sha256", data.get("source_sha256"))
    for name, expected in hashes.items():
        if base.sha(ROOT/name) != expected:
            raise ValueError(f"changed parent input {name}")
    return data


def stage(work):
    parent = receipt(REPLIES, "802cf4fcdab428a79122bb3b249de7d5e9e7ca92e427bab4cd2b9696a6df5ccf")
    prior = receipt(PREDECESSOR, "b3f133c60772a5c93d23b9c05b83a5a02ef451518ac5ba07612be6f35e3a4e99")
    original = json.loads(wire.BOUNDARY.read_bytes())["source_trees_sha256"]["tee/boundary/src"]
    if source_tree(base.BOUNDARY) != original:
        raise ValueError("different selected boundary source")
    owned = work/"owned"
    owned.mkdir()
    lib = enrolled.stage_owned(owned)
    boundary_hashes = {p.name:base.sha(p) for p in lib.parent.glob("*.rs")}
    # The selected boundary has two newer decoder sources. Use the exact
    # selected files for both, retain the older grant stages, verify together.
    expected = prior["staged_boundary_sha256"] | {
        name:base.sha(base.BOUNDARY/name) for name in ("attestation_document.rs","signed_fields.rs")}
    if boundary_hashes != expected:
        raise ValueError("changed staged grant source")
    root = enrolled.stage_external(work)
    if {p.name:base.sha(p) for p in root.parent.glob("*.rs")} != prior["staged_scheduler_sha256"]:
        raise ValueError("changed external continuation")
    # Strengthen the verified contract on the original method. Keep its
    # entire executable body, including all of its early returns.
    signature = "pub fn answer<K:Aead>(mut self, mut primitive:K, grant:ExternalGrant)->(out:Option<ExternalWriter>)"
    contract = "\n        requires self.valid(),\n        ensures out matches Some(w) ==> {"
    stronger = """
        requires self.valid(),
        ensures out.is_some()==registered_response::<K>(self.state(),self.prefix().skip(4),self.assignment(),
            self.material().first(),self.material().second(),self.material().rx(),grant),
            out matches Some(w) ==> {"""
    root.write_text(wire.once(root.read_text(),signature+contract,signature+stronger))
    with root.open("a") as dest:
        dest.write(EPOCH.read_text())
        dest.write(ARTICLE.read_text())
    driver_dir = work/"driver"
    driver_dir.mkdir()
    wire.interleaved.stage(driver_dir)
    driver = driver_dir/"query_driver.rs"
    with driver.open("a") as dest:
        dest.write(wire.SUPPLEMENT.read_text())
    if base.sha(driver) != parent["staged_scheduler_sha256"]:
        raise ValueError("changed issued-reply driver")
    entries = {
        "query_driver": (driver, []),
        "wire_origin": (wire.SOURCE, ["query_driver"]),
        "issued_inputs": (wire.INPUTS, ["query_driver","wire_origin"]),
        "application_frame": (wire.FRAME, []),
        "confined_boundary": (lib, []),
        "issued_outputs": (wire.OUTPUTS, ["issued_inputs","wire_origin","query_driver","application_frame","confined_boundary"]),
    }
    entries["external_continuation"] = (root, list(entries))
    return parent, entries


def native(work, entries, rustc, verus):
    build = work/"rust"
    build.mkdir()
    search = ["-L", f"dependency={build}", "-L", f"dependency={verus.parent}"]
    def libraries(names):
        return [item for name in names for item in ("--extern",f"{name}={build}/lib{name}.rlib")]
    for name,(path,deps) in entries.items():
        command([rustc,"--edition=2021","--crate-type","lib","--crate-name",name,"--out-dir",build,
                 *search,"--extern",f"vstd={verus.parent}/libvstd.rlib",*libraries(deps),path],work)
    test = build/"vectors.rs"
    test.write_text("mod enrolled {\n" + "".join(f"include!({json.dumps(str(p))});\n" for p in (ROSTER_FIXTURE,FIXTURE))
                    + "}\nfn main() { enrolled::verify_registered(); }\n")
    command([rustc,"--edition=2021",*search,*libraries(entries),test,"-o",build/"vectors"],work)
    result = command([build/"vectors"],work).strip()
    if result != "21 issued responder, registered grant, ciphertext and receipt cases":
        raise ValueError("unexpected registered client execution")
    return result


def replay(work):
    parent, entries = stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    if base.sha(rustc) != parent["rustc_sha256"] or any(
            base.sha(verus.parent/name) != h for name,h in parent["tools_sha256"].items()):
        raise ValueError("different selected tools")
    flags = [verus,"--no-cheating","--triggers-mode","silent","--num-threads","3","--rlimit","60",
             "--crate-type","lib","--out-dir",work,"-L",f"dependency={work}"]
    counts = {}
    checks = {}
    for name,(path,deps) in entries.items():
        check = [*flags,"--crate-name",name]
        for dep in deps:
            check.extend(["--import",f"{dep}={work}/{dep}.vir","--extern",f"{dep}={work}/lib{dep}.rlib"])
        checks[name] = check
        counts[name] = base.strict([*check,"--compile","--export",work/(name+".vir"),path],work)
    root = entries["external_continuation"][0]
    runtime = native(work,entries,rustc,verus)
    enrolled.reject(work,root,CONTROLS,[*checks["external_continuation"],root],full_count=counts["external_continuation"])
    paths = (Path(__file__),ARTICLE,EPOCH,FIXTURE,REPLIES,PREDECESSOR,ROSTER_FIXTURE,
             Path(enrolled.__file__),wire.BOUNDARY)
    return {"strict_verified":counts,"native_execution":runtime,"rejected_changes":sorted(CONTROLS),
            "staged_grant_sha256":source_tree(entries["confined_boundary"][0].parent),
            "staged_continuation_sha256":source_tree(root.parent),
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in paths},
            "tools_sha256":parent["tools_sha256"],"rustc_sha256":base.sha(rustc)}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
