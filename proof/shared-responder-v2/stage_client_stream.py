"""Extend the checked client with the replica and raw reply for its second flight."""
import shutil

import check_approved_first as parent

HERE = parent.HERE
once = parent.stage.once
RECEIPT = HERE/"approved-first-evidence.json"


def stage(work):
    receipt = parent.parent.reg.receipt(RECEIPT,"c6cd96a7db82313b569cd9f2f9e825ee875b8a01dad4a5b6e4aec66a91d19623")
    _,entries = parent.stage.stage(work)
    if {n:parent.base.sha(p) for n,(p,_) in entries.items()} != receipt["staged_source_sha256"]:
        raise ValueError("different approved-first proof sources")
    for name,h in receipt["staged_trees_sha256"].items():
        if parent.source_tree(entries[name][0].parent)!=h:
            raise ValueError("different approved-first tree "+name)
    driver = entries["query_driver"][0]
    first = """        &&& (cmd matches Command::Ask(Input::InitiatorFirst,id) ==> (a matches Action::Forward(call)
              ==> id<s.owners().len() && call==Call{channel:Input::InitiatorFirst,context:s.owners()[id as int],session:id}))"""
    driver.write_text(once(driver.read_text(),first,first+"\n"+first.replace("InitiatorFirst","InitiatorFinish")))
    path = entries["approved_first"][0]
    s = once(path.read_text(),"out.1 matches Some(w) ==> w.valid()", """out.0 matches Some((a,_)) ==> (p matches Payload::Finish(f) ==> {
                let row=final(self).raw().last();
                let ctx=old(self).approvals()[id as int].source().context;
                &&& id<old(self).approvals().len()
                &&& final(self).log().last().0==Call{channel:Input::InitiatorFinish,context:ctx,session:id}
                &&& row.0.port==Input::InitiatorFinish && row.0.address==Address::Session((ctx+1) as u128,(id+1) as u128)
                &&& row.0.value==issued_inputs::Value::Peer(f@.take(32),f@.skip(32))
                &&& (a is Finished ==> row.1==Some(Reply::Finish(issued_outputs::Status::Ok)))
            }),
            out.1 matches Some(w) ==> w.valid()""")
    s = once(s,"proof {self.traffic_step(old(self));}", """proof {
            self.traffic_step(old(self));
            if p is Finish && out.0.is_some() {
                query_driver::owners_step(old(self).run().relay().schedule(),Command::Ask(Input::InitiatorFinish,id));
                issued_outputs::issued_public::history(&self.run.relay());
                let at=self.log().last().0;
                let (ev,r)=self.raw().last();
                assert(ev.address==issued_inputs::replica(at));
                assert(ev.value==issued_inputs::tuple(p));
                assert(issued_outputs::interpret(ev,r).0==issued_outputs::view(out.0.unwrap().0));
            }
        }""")
    path.write_text(s)
    for name,deps in [("client_stream_io",["confined_boundary","wire_origin"]),("client_stream",list(entries)+["client_stream_io"])]:
        path=work/(name+".rs")
        shutil.copyfile(HERE/path.name,path)
        entries[name]=(path,deps)
    return receipt,entries
