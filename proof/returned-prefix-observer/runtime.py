"""Extend the original Snow fixture while retaining its verified two-address comparisons."""

def run(root,here,work,verifier,deps,lib,load):
    frozen=root/"proof/issued-execution-history"
    parent=load("earlier_execution_fixture",frozen/"runtime.py")
    combined=work/"fixture-sources"
    combined.mkdir()
    template=(frozen/"vectors.rs").read_text()
    point="fn capture_vectors(){"
    if template.count(point)!=1:raise ValueError("different ordinary fixture entry")
    (combined/"vectors.rs").write_text(template.replace(point,point+"\n    prefix_vectors();")+"\n"+(here/"vectors.rs").read_text())
    previous=parent.exercise(root,combined,work/"run",verifier,deps,lib,load)
    summary=(work/"run/fixture/returned-prefix-result.txt").read_text().strip()
    expected="4 overlapping schedules; 8 terminal prefixes; 28 witnessed unreturned calls; 1 preserved earlier match and 1 unresolved failed finish"
    if summary!=expected:raise ValueError("missing original participant observations")
    return {"summary":summary,"repetitions":previous["repetitions"],"fixture_sha256":previous["full_template_sha256"],
            "addresses":[[0,7],[1,5]],"owners":[19,23],"proper_prefixes":[0,1,2,3],"latch_widths":[0,1,2,3,4],
            "pending_inside_actual_raw":28,"two_distinct_complete_headers_before_install":True,
            "earlier_match_survives_failed_finish":True,"sibling_reply_known_before_install":True,"failed_finish_private_status":None,
            "cross_incarnation_bytes":0,"external_connections":0,"production_probability":None}
