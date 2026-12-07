"""Carry the actual producer's erased cancellation witness into each issued private return."""
import shutil

import check_socket_prediction as prior
import check_recorded_producer_agreement as recorded
import check_enrolled_callback as enrolled

HERE = prior.HERE
once = prior.stage.once
POLL_RECEIPT = recorded.HERE / "recorded_producer_agreement_evidence.json"


def install(entries, work, article):
    receipt = prior.graph.reg.receipt(POLL_RECEIPT, enrolled.PIN)
    enrolled_receipt = prior.graph.reg.receipt(enrolled.HERE / "enrolled_callback_evidence.json",
                                "a8b9008489df08447ce8486cbd5eb738c3e0a1338903f318afe38a9c11bbee59")
    for name, digest in receipt["parents_sha256"].items():
        if prior.base.sha(prior.parent.ROOT / name) != digest:
            raise ValueError("different recorded poll parent " + name)
    lib = entries["confined_inference"][0]
    measured = recorded.extend_inference(work)
    for name, digest in receipt["staged_model_sha256"].items():
        path = measured.with_name(name)
        if prior.base.sha(path) != digest:
            raise ValueError("different measured inference " + name)
    for name, addition in (("generation_verified.rs", enrolled.GEN), ("text.rs", enrolled.TEXT)):
        with measured.with_name(name).open("a") as f:
            f.write("\n" + addition.read_text())
    enrolled.generic(measured)
    for name, digest in enrolled_receipt["staged_model_sha256"].items():
        path = measured.with_name(name)
        if prior.base.sha(path) != digest:
            raise ValueError("different stopped-poll model " + name)
        shutil.copyfile(path, lib.with_name(name))
    # These are the ordinary closure-based Producer and its Handler impl.
    # The public, fixed and scheduled adapters later in the crate retain their own types.
    prod = entries["confined_producer"][0]
    s = prod.read_text()
    begin = s.index("pub struct Producer<")
    end = s.index("/// The concrete producer", begin)
    target = work / "ordinary.rs"
    chunk = s[begin:end]
    marker = "impl<'a,F:FnMut()->bool> Handler for Producer<'a,F>"
    run, handler = chunk.split(marker)
    target.write_text(run)
    recorded.extend_producer(target)
    before, specifications = target.read_text().split("#[cfg(verus_keep_ghost)] use confined_inference::generation_verified as gv;")
    before = once(before, "ensures actual_status(completion)==", """ensures gv::stopped_prefix(baseline(old(self).weights(),old(self).shape(),request@,old(output).len() as nat).1,final(self).decisions()),
            actual_status(completion)==""")
    port = enrolled.PORT.read_text()
    baseline = recorded.read_between(port, "pub open spec fn baseline(", "pub open spec fn governed(")
    start = port.index("pub type Policy=spec_fn(")
    stop = port.index("\n}", port.index("assert(a =~= b);", start)) + 2
    specifications += "\nverus! {\n" + baseline + port[start:stop] + "\n}\n"
    handler = once(handler, "    closed spec fn ready(", """    open spec fn callback_decisions(&self)->Seq<bool>{ self.decisions() }
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{
        actual_status(c)==ordinary_status(self.weights(),self.shape(),q,o.len(),tape)
            && gv::stopped_prefix(baseline(self.weights(),self.shape(),q,o.len()).1,tape)
    }
    closed spec fn ready(""")
    prod.write_text(s[:begin] + before.rstrip() + "\n" + marker + handler + s[end:]
                    + "\n#[cfg(verus_keep_ghost)] use confined_inference::generation_verified as gv;\n" + specifications)

    composition = entries["confined_boundary"][0].with_name("composition.rs")
    s = composition.read_text()
    marker = "    fn invoke(&mut self, request: &[u8], output: &mut [u8])"
    s = once(s, marker, """    open spec fn callback_decisions(&self)->Seq<bool>{Seq::empty()}
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{true}
""" + marker)
    start = s.index(marker)
    i = s.index("ensures ", start) + len("ensures ")
    composition.write_text(s[:i] + "old(self).measured(request@,final(output)@,completion,final(self).callback_decisions()),\n            " + s[i:])
    for name in ("owned_application", prior.stage.APP):
        root = entries[name][0]
        p = root.with_name("owned_records.rs")
        s = once(p.read_text(), "record:Vec<u8>, before:Ghost<H>", "decisions:Ghost<Seq<bool>>, record:Vec<u8>, before:Ghost<H>")
        s = once(s, "    pub closed spec fn before(&self)", "    pub closed spec fn decisions(&self)->Seq<bool>{self.decisions@}\n    pub closed spec fn before(&self)")
        s = once(s, "        &&& self.output().len()==r", "        &&& self.before().measured(req.skip(9),self.output(),self.completion(),self.decisions())\n        &&& self.output().len()==r")
        s = once(s, "Produced{record:response,", "Produced{decisions:Ghost(handler.callback_decisions()),record:response,")
        p.write_text(s)
        p = root.with_name("selected_producer.rs")
        s = once(p.read_text(), "    closed spec fn ready(", """    closed spec fn callback_decisions(&self)->Seq<bool>{self.producer.decisions()}
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{
        model::actual_status(c)==model::ordinary_status(decoder::bf16_weights(self.bytes()),self.shape(),q,o.len(),tape)
            && confined_inference::generation_verified::stopped_prefix(model::baseline(decoder::bf16_weights(self.bytes()),self.shape(),q,o.len()).1,tape)
    }
    closed spec fn ready(""")
        p.write_text(s)
    dst = entries[prior.stage.APP][0]
    shutil.copyfile(article, dst.with_name("socket_poll_comparison.rs"))
    with dst.open("a") as f:
        f.write("\n#[cfg(verus_keep_ghost)] pub mod socket_poll_comparison;\n")
