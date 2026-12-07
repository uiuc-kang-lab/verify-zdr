"""Compare the responder's defined-variable search to the history of public first flights."""
import hashlib
import re

import check_executable_observer as base
import query_resources as resources

FIRST = "event first_flight_output((context,is_initiator),pow8(E_i_pub_sent));"
INSERT = "insert published_class((context,is_initiator),pow8(E_i_pub_sent));"
GET = "get published_class(=(context,is_initiator),=pow8(E_i_pub_rcvd))"
QUERIES = {
    "origin": "forall cls: G8_t, ctx: bitstring; event(protected_flight_output(ctx, cls)) ==> event(first_flight_output(ctx, cls))",
    "membership": "event(class_history_disagreement) ==> false",
}


def replace(source, before, after):
    if source.count(before) != 1:
        raise ValueError("changed first-flight game instrumentation site: " + before)
    return source.replace(before, after)


def instrument(source):
    # Select these two structural queries on a copy. The original packet
    # secrecy and correspondence judgments retain their own verifier receipt.
    source, count = re.subn(r"(?ms)^query\b.*?\.", "", source)
    if count != 4:
        raise ValueError("different application packet query set")
    source, count = re.subn(r"(?s)\bproof\s*\{.*?\}",
                            "set autoExpand = false.\nproof { allowed_collisions; expand; simplify; success }",
                            source)
    if count != 1:
        raise ValueError("changed proof script")
    source = replace(source, "let initiator(", """
table published_class(bitstring,G8_t).
event class_history_disagreement.
event first_flight_output(bitstring,G8_t).
event protected_flight_output(bitstring,G8_t).
query event(class_history_disagreement) ==> false.
query ctx:bitstring, cls:G8_t;
    event(protected_flight_output(ctx,cls)) ==> event(first_flight_output(ctx,cls)).

let initiator(""")
    output = "out(c_init2resp_send, (E_i_pub_sent"
    source = replace(source, output, f"{INSERT}\n    {FIRST}\n    {output}")
    process = "let process1succ(H_r3:"
    source = replace(source, process, f"""let published = ({GET} in true else false) in
    if published <> honest_session_r then event_abort class_history_disagreement else
    {process}""")
    output = "out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok"
    return replace(source, output,
                   "event protected_flight_output((context,is_initiator),pow8(E_i_pub_rcvd));\n    " + output)


def verify(work):
    cv = resources.ROOT / ".tools/formal/cryptoverif2.13"
    tool = cv / "cryptoverif"
    library = cv / "examples/noiseNK/mylib.cvl"
    packet = resources.underlying()
    if base.sha(library) != packet["library_sha256"]:
        raise ValueError("unqualified game library")
    version = base.capture([tool, "-help"], work)[1].splitlines()[0]
    if not version.startswith("Cryptoverif 2.13."):
        raise ValueError("unexpected CryptoVerif version")

    good = instrument(resources.generate())
    cases = {
        "published_history": (good, set(QUERIES)),
        "lost_context": (replace(replace(good, INSERT, INSERT.replace("(context,is_initiator)", "empty_bitstring")),
                                 GET, GET.replace("(context,is_initiator)", "empty_bitstring")), {"origin"}),
        "wrong_origin_event": (replace(good, FIRST, FIRST.replace("is_initiator", "is_responder")), {"membership"}),
    }
    results = {}
    for name, (model, desired) in cases.items():
        path = work / (name + ".cv")
        path.write_text(model)
        _, log = base.capture([tool, "-lib", library.with_suffix(""), path], work)
        # An exact result has no probabilistic suffix. In particular, an
        # otherwise successful run that eliminated collisions must fail here.
        proved = set(re.findall(r"^RESULT Proved (.+)$", log, re.M))
        if proved != {QUERIES[k] for k in desired}:
            raise ValueError(f"{name}: unexpected set or bound for structural query: {proved}")
        failures = [line.removesuffix(".") for line in re.findall(r"^RESULT Could not prove (.+)$", log, re.M)]
        missing = set(QUERIES) - desired
        if (("All queries proved." in log) != (not missing)
                or len(failures) != len(missing) or any(QUERIES[k] not in failures for k in missing)):
            raise ValueError(f"{name}: unexpected negative control: {failures}")
        results[name] = {"model_sha256": hashlib.sha256(model.encode()).hexdigest(),
                         "exact": sorted(desired), "unproved": sorted(missing)}
    return {"queries": QUERIES, "cases": results, "tool_sha256": base.sha(tool),
            "library_sha256": base.sha(library), "version": version}
