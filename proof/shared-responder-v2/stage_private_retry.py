"""Add independent receipt scheduling to the existing private-port application."""
import shutil
from pathlib import Path

from stage_private_ideal_port import once

ARTICLE = Path(__file__).with_name("retry_private_port.rs")
INPUTS = (Path(__file__), ARTICLE)


def attach(root):
    read = "    fn read(&mut self)->(out:Option<Submission>)"
    receiver = "    open spec fn same_receiver(&self,next:&Self)->bool{true}"
    read_post = "        ensures final(self).address()==old(self).address(),final(self).delivered()==old(self).delivered(),"
    source = once(root.read_text(), read, receiver + "\n" + read)
    root.write_text(once(source, read_post, read_post + "old(self).same_receiver(final(self)),"))

    steps = root.with_name("application_steps.rs.in")
    source = steps.read_text()
    submit = "    pub fn submit(&mut self,socket:usize)->(out:Outcome)"
    if source.count(submit) != 1:
        raise ValueError("different application submission")
    start = source.index(submit)
    end = source.index("    {", start)
    post = "            old(self).log().is_prefix_of(final(self).log()),"
    receiver_post = """
            socket<old(self).seats().len() ==> (old(self).seats()[socket as int].port()==final(self).seats()[socket as int].port() ||
                old(self).seats()[socket as int].port().same_receiver(&final(self).seats()[socket as int].port())),"""
    strengthened = once(source[start:end], post, post + receiver_post)
    steps.write_text(source[:start] + strengthened + source[end:])

    # Keep the original reader body and make its custody guarantees available
    # to both private-port implementations.
    port = root.with_name("borrowed_ideal_receipt.rs")
    source = port.read_text()
    read = "    fn read(&mut self)->(r:Option<Submission>){"
    start = source.index(read)
    end = source.index("    fn complete(&mut self", start)
    original = source[start:end]
    method = """    pub(super) fn read_private_input(&mut self)->(r:Option<Submission>)
        ensures final(self).grant()==old(self).grant(),final(self).held()==old(self).held(),
            final(self).id()==old(self).id() && final(self).body()==old(self).body(),
            final(self).records()==old(self).records() && final(self).legacy_returns()==old(self).legacy_returns(),
            r.is_some()==!old(self).consumed() && final(self).consumed(),
            r matches Some(s) ==> s.id==old(self).id() && s.body@==old(self).body(),
    {"""
    helper = once(original, read, method)
    source = once(source, original, read + "self.read_private_input()}\n")
    install = "    pub fn install(accepted:Accepted"
    source = once(source, install, helper + install)
    port.write_text(source + '\n#[path="retry_private_port.rs"] pub mod retry_private_port;\n')
    shutil.copyfile(ARTICLE, port.with_name(ARTICLE.name))
