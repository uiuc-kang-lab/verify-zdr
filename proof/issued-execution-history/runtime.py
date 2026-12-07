"""Add independent public-pipe and private-recipient observations to the frozen two-owner fixture."""
from pathlib import Path
import json
from types import SimpleNamespace

def exercise(root,here,w,verifier,deps,library,load,law_root=None):
    returned=load('history_returned_vectors',root/'proof/returned-header-bank/runtime.py')
    old_load=returned.load
    def parent_fixture(root_,here_,work_,imports_,v_,library_,loader):
        parent=old_load('original_interleaved_vectors',root/'proof/interleaved-issued-application/runtime.py')
        path=here_/'vectors.rs'
        code=parent.change(path.read_text(),'use b::endpoint::returned::','use interleaved::endpoint::returned::')
        code=parent.change(code,'fn main() {','fn main() {\n    capture_vectors();')
        path.write_text(code+'\n'+(here/'vectors.rs').read_text())
        return parent.fixture(root_,here_,work_,deps,verifier,library,loader)
    def patched_load(name,path):
        old=old_load(name,path)
        return SimpleNamespace(change=old.change,fixture=parent_fixture) if name=='returned_bank_fixture' else old
    returned.load=patched_load
    w.mkdir()
    record=returned.fixture(root,w,verifier)
    model=load('history_workload_calculator',(law_root or root)/'proof/joint-workload-refinement/refine.py')
    words=observations(w/'fixture', model)
    return {'captured_words':words,'finite_link_example':finite_links(words),'full_template_sha256':record['compiled_fixture_sha256'],'repetitions':record['repeat_runs'],
            'feedback_words':[[0,7],[1,5],[1,5],[0,7]],'raw_returned_counts':[1,0,1,3],
            'physical_order':[[0,7],[1,5],[0,7],[1,5]],'install_additional_bytes':0,
            'observer_values':{'both_completed':True,'stop_after_B':False,'other_incarnation':False,
                'failed_flush_after_full_receipt':None,'positive_then_zero':None,'positive_then_failed':None,'raw_before_install':None,'sibling_return_before_its_install':None},
            'raw_bytes_compared_to_per_owner_fifo':True,'oracle_for_expected_test_bit':False,
            'attestation':'development-only named non-Nitro policy','external_connections':0}


def observations(folder, model):
    """Read only messages the ordinary participant returned and bytes observed on its two pipes."""
    result = {}
    registrations = [{"address": [0, 7], "owner": 19}, {"address": [1, 5], "owner": 23}]
    for name in ("completed", "stopped", "stale-test", "failed"):
        program, steps, raw_word = [], [], []
        partial, vote = None, "missing"
        for line in (folder / f"history-{name}.txt").read_text().splitlines():
            kind, *fields = line.split("|")
            if kind == "vote":
                if vote != "missing":
                    raise ValueError("duplicate vote")
                vote = {"1": True, "0": False, "?": None}[fields[0]]
                continue
            if kind == "uncovered":
                partial = dict(zip(("client", "server"), fields, strict=True))
                if not all(partial.values()):
                    raise ValueError("expected actual traffic before the failed flush")
                continue
            if kind != "row" or len(fields) != 6:
                raise ValueError("unknown execution return")
            slot, generation, signal, client, server, record = fields
            address = [int(slot), int(generation)]
            private = [] if record == "-" else [{"address":address, "kind":"record", "bytes":record}]
            raw_word.append(dict(address=address, signal=signal, client=client, server=server, private=private))
            if len(steps) < 2:
                action = dict(address=address, op="checkpoint", size=len(bytes.fromhex(client)))
                program.append(dict(zero=action, one=action))
                event = "cut"
            else:
                zero = dict(address=address, op="finish", stop=False)
                one = dict(address=address, op="finish", stop=True)
                program.append(dict(zero=zero, one=one))
                action = one if signal == "01" else zero
                event = "complete" if private else "stop"
            steps.append(dict(action=action, kind=event, client=client, server=server, private=private))
        observer = dict(program=program, signal_on_record=dict(address=[1,5] if name=="stopped" else [1,6],status=0),
                        stop_after_signal=False, test_record=dict(address=[0,8] if name=="stale-test" else [0,7],status=0),
                        prefix_test=None)
        if vote == "missing" or (vote is None) != (partial is not None):
            raise ValueError("wrong coverage marker")
        checked = model.history(observer, steps, len(steps), registrations)
        if raw_word != checked or vote is not None and bool(model.test(observer, [], checked)) != vote:
            raise ValueError("direct bank word/test differs from independent workload evaluator")
        result[name] = dict(prefix=[], covered_word=raw_word if vote is not None else None,
                            retained_prefix=raw_word if vote is None else None, partial_turn=partial, vote=vote)
    return result


def finite_links(cases):
    # One public prefix, one observer. A stopped sampling tape may be empty.
    full = cases["completed"]["covered_word"]
    failed = cases["failed"]["covered_word"]
    if failed is not None or full[:3] != cases["failed"]["retained_prefix"]:
        raise ValueError("different causal fork before the failed receipt flush")
    ideal = [full, []]
    physical = [full, [], failed]
    reference_weights, participant_weights = [1, 2], [2, 3, 1]
    links = [(0, 0, 2), (1, 1, 3), (1, 2, 1)]
    left = [sum(w for i, j, w in links if i == k) for k in range(len(ideal))]
    right = [sum(w for i, j, w in links if j == k) for k in range(len(physical))]
    if left != [2*w for w in reference_weights] or right != participant_weights:
        raise ValueError("different marginal normalization")
    def target(word):
        return any(r["address"] == [0, 7] and r["kind"] == "record" and bytes.fromhex(r["bytes"])[9] == 0
                   for row in word for r in row["private"])
    def ledger(observations):
        lo = sum(w*int(word is not None and target(word)) for word,w in zip(observations,right))
        hi = lo + sum(w for word,w in zip(observations,right) if word is None)
        risk = sum(w for i,j,w in links if observations[j] is None or ideal[i] != observations[j])
        return lo, hi, risk
    lo, hi, bad = ledger(physical)
    expected = sum(w*int(target(x)) for w,x in zip(left,ideal))
    if (expected,lo,hi,bad)!=(2,2,3,1):
        raise ValueError("incorrect stopped-capture discrepancy")
    changed = json.loads(json.dumps(physical))
    changed[0][0]["client"] += "00"
    if ledger(changed)!=(2,3,3):
        raise ValueError("one identical vote hid a changed public byte")
    return dict(reference_tickets=reference_weights, physical_tickets=participant_weights,
                refinements=[2,1], common_weight=sum(left), scaled_reference_votes=expected,
                participant_vote_interval=[lo,hi], unmatched_weight=bad,
                unmatched_after_one_public_byte_change=3)
