"""Add the stamped response journal to a staged, receiver-aware issued game."""
from pathlib import Path
import shutil


HERE = Path(__file__).resolve().parent
POLL = HERE.parent / "response-token-budget/disclosed_poll.rs"
INPUTS = (Path(__file__).resolve(), HERE / "issued_poll_journal.rs", POLL)


def attach(entry):
    if "pub mod disclosed_poll;" in entry.read_text():
        raise ValueError("poll journal already staged")
    concrete = entry.with_name("concrete_response_round.rs")
    if "pub proof fn enrolled_returns<" not in concrete.read_text():
        raise ValueError("the pre-call registered receiver proof is required")
    staged = entry.with_name(POLL.name)
    text = POLL.read_text()
    anchor = "&&& out.0.is_some()==enabled && c.initial_header()==(out.0==Some(real::Outcome::Published))"
    if text.count(anchor) != 1:
        raise ValueError("different selected source poll sample")
    # Publish provenance of its already-sampled Work. The executable body is unchanged.
    staged.write_text(text.replace(anchor, "&&& c.work.unwrap().order().ep()==old(app).seats()[s as int].account()->Active_0.order().ep()\n        " + anchor))
    shutil.copyfile(HERE / "issued_poll_journal.rs", entry.with_name("issued_poll_journal.rs"))
    concrete_text = concrete.read_text()
    marker = "&&& s.trial.a==a.journal() && s.trial.b==b.journal() && e@.attached()==attachment(*a,*b,s)"
    if concrete_text.count(marker) != 1:
        raise ValueError("different existing local response observer")
    # Its existing call to classify already establishes this identity. Carry it
    # through the local publication so the exact decision certificate remains usable.
    concrete_text = concrete_text.replace(marker, "&&& e@.source()==*a && e@.committed()==*b\n        " + marker)
    concrete.write_text(concrete_text + '\ninclude!("issued_poll_journal.rs");\n')
    with entry.open("a") as out:
        out.write("\npub mod disclosed_poll;\n")

    # Expand the last ticket's contribution before using the category partition.
    # The receiver-aware graph needs this instantiation of the induction hypothesis.
    partition = entry.with_name("stopped_response_game.rs")
    text = partition.read_text()
    site = "        assert((c==Category::Agree)==(a==b));"
    if text.count(site) != 1:
        raise ValueError("different stopped partition induction")
    partition.write_text(text.replace(site, site + """
        let class=|x:Side<S,R,C,T,P,U,A>|classify(l,r,f,link,x);
        let pre=rows.drop_last();
        assert(cause(l,r,p).is_none()==(a==b));
        assert forall|key:Category| #[trigger] mass(rows,class,key)==mass(pre,class,key)
            +(if c==key {w} else {0nat}) by {
            let tally=|x:Side<S,R,C,T,P,U,A>| if class(x)==key {1nat}else{0nat};
            assert(expectation(rows,tally)==expectation(pre,tally)+w*tally(p));
            if c==key {} else {}
        }
        assert(weight(rows)==weight(pre)+w);
        assert(shared_bit::loss(l,r,rows)==shared_bit::loss(l,r,pre)+(if a==b {0nat}else{w})) by {
            match cause(l,r,p) {None=>{},Some(Difference::Public)=>{},Some(Difference::Private)=>{}}
        }"""))
