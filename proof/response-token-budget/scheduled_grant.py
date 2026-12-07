"""Preserve eligibility for the first responder send after a genuine request grant."""
import argparse
import json
from pathlib import Path
import re

import provider_graph as provider

HERE = Path(__file__).resolve().parent
PARENT = "7d53ba1b1c79ef8adea17a5d42e48502602ba6cb5456cc761e4dc5ef00cfae70"
parent = provider.parent
replace = provider.replace


def method_contract(file, name, condition):
    text = file.read_text()
    at = text.index("fn " + name + "(&mut self,")
    i = text.index("ensures ", at) + len("ensures ")
    file.write_text(text[:i] + condition + ",\n            " + text[i:])


def strengthen(nodes):
    driver = nodes["query_driver"][0]
    driver.write_text(driver.read_text() + "\n" + (HERE / "scheduled_grant.rs.in").read_text())
    relay = nodes["wire_origin"][0]
    text = relay.read_text()
    for before, after in (
        ("&&& self.driver.valid()", "&&& self.driver.valid() && self.schedule().response_ordered()"),
        ("let a=self.driver.step(cmd);", "proof {self.schedule().keep_response_order(cmd);}\n        let a=self.driver.step(cmd);"),
        ("let a=r.driver.step(Command::Ask(Input::Start,0));", """proof {
            query_driver::Snapshot::empty_response_order(epochs,attempts);
            r.schedule().keep_response_order(Command::Ask(Input::Start,0));
        }
        let a=r.driver.step(Command::Ask(Input::Start,0));"""),
        ("let at=match self.driver.step(Command::Ask(Input::Context,id))", """proof {self.schedule().keep_response_order(Command::Ask(Input::Context,id));}
        let at=match self.driver.step(Command::Ask(Input::Context,id))"""),
        ("let at=match self.driver.step(Command::Ask(ch,id))", """proof { self.schedule().keep_response_order(Command::Ask(ch,id)); }
        let at=match self.driver.step(Command::Ask(ch,id))"""),
        ("let (out,decision)=self.invoke(at,arg);", """proof {
            if ch==Input::ResponderReceive {old(self).schedule().receive_opens_send(id);}
        }
        let (out,decision)=self.invoke(at,arg);"""),
        ("Some((out,decision))\n    }", """proof {
            if arg is Receive && out is Quiet && decision is One {
                let l=self.log();let a=decision->One_0;
                assert(at.context==id);
                assert(l.take(l.len()-1) =~= old(self).log());
                assert(grants_at(l,l.len()-1,id,a));
                assert(granted(l,id,a));
            }
        }
        Some((out,decision))
    }"""),
    ):
        text = replace(text, before, after)
    marker = "pub open spec fn permitted("
    text = replace(text, marker, """pub open spec fn response_ready(s:query_driver::Snapshot,l:Log,ctx:usize,owner:usize)->bool {
    !stopped(l) && granted(l,ctx,owner) && s.eval(Command::Ask(Input::ResponderSend,ctx)).1 is Forward
}
""" + marker)
    relay.write_text(text)
    method_contract(relay, "traffic", "(r matches Some((Answer::Quiet,Owner::One(a))) && arg is Receive) ==> response_ready(final(self).schedule(),final(self).log(),id,r.unwrap().1->One_0)")
    route = nodes["run_custody"][0].with_name("run_route.rs.in")
    method_contract(route, "traffic", "(out.0 matches Some((GameAnswer::Quiet,Owner::One(_))) && arg is Receive) ==> wire_origin::response_ready(final(self).relay().schedule(),final(self).relay().log(),id,out.0.unwrap().1->One_0)")
    method_contract(nodes["approved_first"][0], "forward",
        "(out.0 matches Some((Answer::Quiet,Owner::One(_))) && p is Receive) ==> wire_origin::response_ready(final(self).run().relay().schedule(),final(self).log(),id,out.0.unwrap().1->One_0)")
    method_contract(nodes["client_stream"][0], "packet",
        "(out matches Some((Answer::Quiet,wire_origin::Owner::One(_))) && p is Receive) ==> wire_origin::response_ready(final(self).clients().run().relay().schedule(),final(self).clients().log(),id,out.unwrap().1->One_0)")
    root = nodes[parent.handoff.OWNED][0]
    steps = root.with_name("application_steps.rs.in")
    text = steps.read_text()
    marker = "pub open spec fn response_due(&self,socket:usize)->bool {"
    text = replace(text, marker, """pub open spec fn response_permitted(&self,ctx:usize,attempt:usize)->bool {
    wire_origin::response_ready(self.hub().clients().run().relay().schedule(),self.log(),ctx,attempt)
}
""" + marker)
    marker = "&&& (out==Outcome::Waiting)==(self.log()==prior.log())"
    first, tail = text.split("pub open spec fn prepared_return", 1)
    text = first + "pub open spec fn prepared_return" + replace(tail, marker, marker + """
        &&& prior.response_permitted(initial.order().ep().context,initial.order().ep().attempt)
            ==> self.log().len()==prior.log().len()+1""")
    steps.write_text(text)
    for file in (steps,root.with_name("application_input_steps.rs.in")):
        s = file.read_text()
        marker = "w.grant()==Some(final(self).log()) && !w.attempted_response()"
        file.write_text(replace(s, marker, marker + " && final(self).response_permitted(w.order().ep().context,w.order().ep().attempt)"))


def prepare(work, cache):
    sha = provider.grant.registered.sha
    record = HERE / "provider-graph-evidence.json"
    if sha(record) != PARENT: raise ValueError("different provider graph receipt")
    receipt = json.loads(record.read_bytes())
    if any(sha(HERE / n) != v for n,v in receipt["source_sha256"].items()):
        raise ValueError("different provider graph qualification")
    _, profile, lower = parent.authenticated_inputs()
    if any(receipt[k] != lower[k] for k in ("tools_sha256", "rustc_sha256", "issued_game_sha256")):
        raise ValueError("different issued game or compiler")
    receiver = provider.grant.registered.authenticate(provider.grant.registered.RECEIVER,provider.grant.registered.RECEIVER_SHA)
    apps = work / "applications"
    nodes, counts, _ = provider.grant.continuity.stage(apps, lower, receiver)
    provider.grant.strengthen(nodes[parent.handoff.OWNED][0])
    provider.strengthen(nodes)
    trees = parent.handoff.identity.tree_manifest
    manifest = parent.stopped.previous.manifest
    supplied = cache / "applications/exports"
    if (trees(nodes,receipt["application_verified"]) != receipt["application_trees_sha256"] or
        manifest(supplied,nodes) != receipt["application_exports_sha256"]):
        raise ValueError("different provider application sources or exports")
    hashes = {p.name:sha(p) for p in (Path(__file__), HERE/"scheduled_grant.rs.in")}
    pins = {f:sha(supplied/f) for n in nodes for f in (n+".vir","lib"+n+".rlib")}
    strengthen(nodes)
    counts["query_driver"] += 3
    rebuild = []
    for n, (_,deps) in nodes.items():
        if n=="query_driver" or any(d in rebuild for d in deps): rebuild.append(n)
    changed = trees(nodes,rebuild)
    verus = parent.handoff.route.qualified_tools(lower)
    parent.handoff.identity.verify(apps,nodes,counts,rebuild,verus,supplied,pins)
    exports = apps/"exports"
    name = parent.stopped.previous.NAME
    imports = parent.stopped.previous.application_imports(lower["dependency_closure"])
    if imports != profile["imported_crates"]: raise ValueError("different journal imports")
    bodies,digest = parent.compile_calibration(work/"journals",verus,exports,imports,profile)
    if bodies!=receipt["response_calibration_verified"] or digest!=receipt["response_round_source_sha256"]:
        raise ValueError("different journal")
    reject(apps,nodes,verus)
    if changed!=trees(nodes,rebuild) or any(sha(HERE/n)!=v for n,v in hashes.items()):
        raise ValueError("changed scheduler source")
    return {"provider_graph_sha256":PARENT,"application_verified":{n:counts[n] for n in rebuild},
            "application_trees_sha256":changed,"application_exports_sha256":manifest(exports,nodes),
            "journal_exports_sha256":manifest(work/"journals",(name,)),"response_calibration_verified":bodies,
            "response_round_source_sha256":digest,"tools_sha256":lower["tools_sha256"],"issued_game_sha256":lower["issued_game_sha256"],
            "rustc_sha256":lower["rustc_sha256"],"source_sha256":hashes,"rejected_change":"abandon_granted_receive_before_response"}


def reject(apps,nodes,verus):
    name="wire_origin"
    root,deps=nodes[name]
    original=root.read_text()
    anchor="if !matches!(ch,Input::ResponderReceive) {\n            let feedback=match"
    try:
        root.write_text(replace(original,anchor,"if matches!(ch,Input::ResponderReceive) {self.local(Command::Feedback(ch,id,Feedback::Abandon));}\n        "+anchor))
        flags=parent.flags_for(verus,apps/"exports",name,deps,apps)
        rc,log=parent.game.issued.base.checked([*flags,"--verify-root","--verify-function","Relay::traffic",root],apps)
    finally:
        root.write_text(original)
    if rc!=1 or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors? ",log) or "postcondition not satisfied" not in log or str(root)+":" not in log or re.search(r"timed out|resource limit|internal error|error\[E",log,re.I):
        raise ValueError("unexpected abandoned receipt control\n"+log[-2500:])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider-work",type=Path,required=True)
    parser.add_argument("--work",type=Path,required=True)
    args=parser.parse_args()
    args.work.mkdir()
    print(json.dumps(prepare(args.work.resolve(),args.provider_work.resolve()),sort_keys=True,indent=2))
