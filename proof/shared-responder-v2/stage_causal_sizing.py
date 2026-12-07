"""Add a prior public size decision to the V2 honest Response call."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = tuple(HERE / path for path in (
    "stage_causal_sizing.py", "causal_sizing.rs", "response_cut.rs.in", "real_response_cut.rs.in",
    "committed_response_cut.rs.in", "first_missing.rs.in"))
DELTAS = {"owned_application": 7, "committed_application": 3}


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("wrong response source: " + old[:65])
    return text.replace(old, new)


def attach(root, committed=False):
    step = root.with_name("application_steps.rs.in")
    source = step.read_text()
    resolver = source.index("    pub fn respond(")
    end = source.index("\n    fn client_receive(",resolver)
    old = source[resolver:end]
    split = old.index("\n    {\n")
    spec, body = old[:split], old[split:]
    strong = once(spec, "        ensures ", "        ensures final(self).response_call(old(self),socket,out),\n            ")
    witness = """
        proof {
            issued_outputs::issued_public::history(&old(self).hub().clients().run().relay());
            issued_outputs::issued_public::history(&self.hub().clients().run().relay());
        }
"""
    body = once(body, "        outcome\n", witness + "        outcome\n")
    body = once(body, """        if socket>=self.seats.len(){return Outcome::Waiting;}
        let Account::Active(w)=&mut self.seats[socket].account else{return Outcome::Waiting;};
        if w.grant.is_none() || w.answered{return Outcome::Waiting;}""", """        if !self.response_ready(socket) {return Outcome::Waiting;}
        let Account::Active(w)=&mut self.seats[socket].account else{unreachable!()};""")
    additions = (HERE / "response_cut.rs.in").read_text()
    if committed:
        additions = once(additions,"OPERAND_VALID","v@==w.order().response_packet()")
        extra = """            old(self).response_due(socket) ==> {
                let w=final(self).seats()[socket as int].account()->Active_0;
                let oldw=old(self).seats()[socket as int].account()->Active_0;
                &&& w.order().prediction().response_body==choice.unwrap_or(oldw.order().prediction().response_body)
                &&& w.order().prediction().request_body==oldw.order().prediction().request_body
                &&& (final(self).log().len()>old(self).log().len() ==> (final(self).log().last().1
                    matches Payload::Response(v,false) && v@==w.order().response_packet()))
            },
"""
        strong = strong.replace("pub fn respond(&mut self,socket:usize)", "fn respond_with_size(&mut self,socket:usize,choice:Option<u32>)")
        strong = once(strong, "            forall|i:int|", extra + "            forall|i:int|")
        body = once(body, "        w.answered=true;", """        if let Some(size)=choice { w.order.prediction.response_body=size; }
        w.answered=true;""")
        original_method = spec + "\n    {self.respond_with_size(socket,None)}\n"
        wrapper = (HERE / "committed_response_cut.rs.in").read_text()
    else:
        additions = once(additions,"OPERAND_VALID", """({
                let invoked=self.handler().calls().last();
                &&& invoked.0==w.order().request().skip(9)
                &&& invoked.1.len()==w.order().ep().response
                &&& prior.handler().allowed(invoked.0,invoked.1,invoked.2)
                &&& confined_boundary::composition::response_for(w.order().request(),invoked.1,invoked.2,
                    v@,w.order().ep().response as usize)
            })""")
        original_method = ""
        wrapper = (HERE / "real_response_cut.rs.in").read_text()
        article = root.with_name("causal_sizing.rs")
        if article.exists() or "pub mod causal_sizing;" in root.read_text():
            raise ValueError("public sizing already installed")
        article.write_bytes((HERE / article.name).read_bytes())
        with root.open("a") as out:
            out.write("\npub mod causal_sizing;\n")
            out.write((HERE / "first_missing.rs.in").read_text())
    step.write_text(source[:resolver] + additions + "\n" + wrapper + "\n" + original_method + strong + body + source[end:])

CONTROLS = (
    ("suppress_real_if_public_rule_declines", "owned_application", "application_steps.rs.in", None,
     "Sessions::respond_real_cut", "if !enabled {return None;}\n    Some(self.respond(decision.address()))",
     "if !enabled || decision.selected().is_none() {return None;}\n    Some(self.respond(decision.address()))"),
    ("use_prior_prediction_after_decline", "committed_application", "application_steps.rs.in", None,
     "Sessions::respond_causal", "let Some(body)=decision.selected() else{return None;};",
     "let body=decision.selected().unwrap_or(0);"),
    ("replace_current_response_choice", "committed_application", "application_steps.rs.in", None,
     "Sessions::respond_causal", "Some(self.respond_with_size(socket,Some(body)))",
     "Some(self.respond_with_size(socket,Some(0)))"),
)


def verify_controls(work, nodes, flags_for):
    """Check each intentionally changed local source against its positive contracts."""
    import shutil
    import subprocess

    results = {}
    for label, crate, filename, module, function, before, after in CONTROLS:
        root = nodes[crate][0]
        copied = work / label
        shutil.copytree(root.parent, copied)
        source = copied / filename
        source.write_text(once(source.read_text(), before, after))
        flags = [*flags_for(crate), "--verify-root", "--verify-function", function, copied / root.name]
        process = subprocess.run(flags, text=True, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = process.stdout
        (work / (label + ".log")).write_text(output)
        if (process.returncode == 0 or "error: postcondition not satisfied" not in output
                or str(source) + ":" not in output or "verified, 1 errors" not in output):
            raise ValueError("unexpected " + label + " diagnostic:\n" + output[-2500:])
        results[label] = "rejected at " + filename + " in " + function
    return results
