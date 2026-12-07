"""Tie the reduced first-flight predicate to the normalized answer on the actual V2 port."""
from pathlib import Path
import shutil

import check_socket_origin as origin

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "first_publications.rs"
PRIOR = Path(origin.__file__).resolve().parents[1] / "noise-packets/flight_history.rs"
VECTORS = HERE / "history_vectors.rs"
EXPECTED = "15 normalized V2 calls preserved context, projected membership, and the full admitted peer"
INPUTS = (Path(__file__), SOURCE, PRIOR, VECTORS)
once = origin.joined.once

def shared_projection(path):
    src = path.read_text()
    def section(a,b):
        assert src.count(a)==1 and src.count(b)==1
        return src[src.index(a):src.index(b)].rstrip()
    return "use query_driver::Call;\nuse vstd::prelude::*;\nverus! {\n" + section("pub type Key =", "pub trait HandshakeOracle") + "\n" + section("pub trait PublicProjection", "struct Row {") + "\n}\n"

def attach(root, prior=PRIOR):
    shutil.copyfile(SOURCE,root.with_name(SOURCE.name))
    root.with_name("prior_membership.rs").write_text(shared_projection(prior))
    text = root.read_text()
    text = once(text,"pub mod issued_public;","pub mod issued_public;\npub mod first_publications;\npub mod prior_membership;")
    anchor = "    fn exchange(&mut self,input:&Submission<'_>)"
    text = once(text,anchor,'''    fn exchange_at(&mut self,input:&Submission<'_>,history:&first_publications::History)->(out:Option<Reply>)
        requires issued_inputs::faithful(input.event()),history.valid(),
            old(self).sent().len()==history.events().len(),
            forall|i:int| 0<=i<history.events().len() ==> {
                let (e,r)=#[trigger] old(self).sent()[i];let (a,b)=history.events()[i];
                e==a && view(b)==interpret(e,r).0
            },
        ensures final(self).sent()==old(self).sent().push((input.event(),out)),
    {self.exchange(input)}
''' + anchor)
    text = once(text,"game:G, sink:S, normalized:Ghost<Seq<(Event,Answer)>>","game:G, sink:S, history:first_publications::History")
    text = once(text,"Replies{game,sink,normalized:Ghost(Seq::empty())}","Replies{game,sink,history:first_publications::History::new()}")
    text = once(text,"{self.normalized@}","{self.history.events()}")
    text = once(text,"    pub closed spec fn raw(","    pub closed spec fn history_valid(&self)->bool {self.history.valid()}\n    pub closed spec fn raw(")
    text = once(text,"&&& self.raw().len()==self.events().len()","&&& self.history_valid()\n        &&& self.raw().len()==self.events().len()")
    text = once(text,"let raw=self.game.exchange(&input);","let raw=self.game.exchange_at(&input,&self.history);")
    text = once(text,"        proof {\n            self.normalized=Ghost(self.normalized@.push((input.event(),out)));","        self.history.record(&input,&out);\n        proof {")
    root.write_text(text)

def fixture(source):
    program = once(VECTORS.read_text(), "fn main()", "pub fn run()")
    source = once(source, "mod predicted {", "mod registered_history_checks {\n" + program + "\n}\nmod predicted {")
    anchor = "    issued_outputs::issuer_submission_vectors::run();"
    return once(source, anchor, "    registered_history_checks::run();\n" + anchor)


def at(method, old, replacement):
    return "issued_outputs", SOURCE.name, "first_publications", method, old, replacement


CONTROLS = (
    ("include_foreign_context", *at("History::contains", "if r.0==ctx {", "if r.0!=ctx {")),
    ("compare_raw_points", *at("History::contains", "policy::same_bytes(&earlier,&class)", "policy::same_bytes(&r.1,&key)")),
    ("make_tag_part_of_membership", *at("History::classify", "context:ctx,peer,matched:hit,cost,origin:",
                                        "context:ctx,peer,matched:hit && peer[32]==0,cost,origin:")),
    ("drop_prewrite_publication", *at("History::record", "self.keys.push((ctx,packet.key));", "let _=(ctx,packet.key);")),
    ("undercount_queried_projection", *at("project_once", "(P::project(key),Ghost(1nat))", "(P::project(key),Ghost(0nat))")),
    ("omit_visited_successful_row", *at("History::contains", "return (true,Ghost(ScanCost{visited:(i+1) as nat,projections}));",
                                        "return (true,Ghost(ScanCost{visited:i as nat,projections}));")),
    ("drop_projection_from_receipt", *at("History::contains", "projections=projections+charge@;", "projections=projections;")),
)
