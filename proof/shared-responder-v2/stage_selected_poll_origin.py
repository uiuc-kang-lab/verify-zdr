"""Locate the first unequal returned poll on separately executed selected-model records."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "selected_poll_origin.rs.in"
INPUTS = (Path(__file__), SOURCE)


def attach(entries):
    source = entries["owned_application"][0].with_name("selected_producer.rs")
    code = source.read_text()
    if code.count("pub fn external_records<") != 1 or "fn compare_returned_polls<" in code:
        raise ValueError("different selected-model application graph")
    source.write_text(code + "\n" + SOURCE.read_text())


CONTROLS = (
    ("credit_the_opposite_return_at_matching_history", "owned_application", "selected_producer.rs", "selected_producer", "common_returns",
     "if i<p.len() && p.take(i)==history {Some(p[i])}", "if i<p.len() && p.take(i)==history {Some(!p[i])}"),
    ("claim_model_agreement_despite_a_changed_poll", "owned_application", "selected_producer.rs", "selected_producer", "compare_returned_polls",
     "|| (a.plain.is_some() && b.plain==a.plain && exists|i:int| #[trigger] different_return(p,q,i))",
     "|| false"),
)
