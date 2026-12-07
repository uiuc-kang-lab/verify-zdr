"""Exercise only the actual archived replay helper's time selection, with a recording verifier."""
import ast


def scheduling(root, mutation=None):
    # Retain the actual assignments/calls that select the archived time window.
    # The packet parsing and signed cryptographic result are independent premises
    # of the checked predecessor; this interpreter just records requested times.
    path=root/"tee/release/qualify_client_session.py"
    source=path.read_text()
    if mutation:
        old,new=mutation
        if source.count(old)!=1:
            raise ValueError("expected a unique source scheduling control")
        source=source.replace(old,new)
    tree=ast.parse(source)
    fn,=[f for f in tree.body if isinstance(f,ast.FunctionDef) and f.name=="check_offer"]
    forwarded,=[n for n in fn.body if isinstance(n,ast.Assign) and
                isinstance(n.targets[0],ast.Name) and n.targets[0].id=="checked"]
    bounds,=[n for n in fn.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple)
             and [t.id for t in n.targets[0].elts]==["low","high"]]
    loop,=[n for n in fn.body if isinstance(n,ast.If) and isinstance(n.test,ast.Name)
           and n.test.id=="verify_clock_window"]
    body=[forwarded,bounds,loop]
    stub=ast.parse("def schedule(offer,binary,policy,selected,challenge,archive,payload):\n"
                   "    verify_clock_window=True\n    result={}\n    return result\n").body[0]
    stub.body[2:2]=body
    code=ast.fix_missing_locations(ast.Module(body=[stub],type_ignores=[]))
    ns={};exec(compile(code,str(path),"exec"),ns)
    return ns["schedule"]


class Recorded:
    def __init__(self):
        self.args=tuple(object() for _ in range(5))
        self.times=[]

    def verify_public_offer(self,binary,policy,pin,challenge,at,payload):
        if (binary,policy,pin,challenge,payload)!=self.args:
            raise ValueError("verifier input changed with time")
        self.times.append(at)


def check_windows(root):
    replay=scheduling(root)
    r=Recorded()
    b,p,pin,c,m=r.args
    selected={"client_policy_sha256":pin}
    base=2**63-1-330
    windows=calls=0
    for width in range(331):
        low=base;high=low+width
        ordered=list(range(low,high+1))
        for i,forwarded in enumerate(ordered):
            archive={"offer_ready_at":low,"phases":[{},{"at":forwarded},{"at":high}]}
            r.times.clear()
            result=replay(r,b,p,selected,c,archive,m)
            if r.times!=[forwarded,*ordered[:i],*ordered[i+1:]]:
                raise ValueError("archived bracket has a missing, duplicate or wrong-context request")
            if result.get("offer_verified_at_every_clock_window_second") is not True:
                raise ValueError("missing checked-window flag")
            windows+=1;calls+=len(r.times)
    try:
        replay(r,b,p,selected,c,{"offer_ready_at":base,"phases":[{},{"at":base},{"at":base+331}]},m)
    except ValueError as exc:
        if str(exc)!="clock window exceeds the Nitro freshness interval":raise
    else:
        raise ValueError("331-second bracket admitted")
    bad_end=scheduling(root,("range(low, high + 1)","range(low, high)"))
    simple={"offer_ready_at":10,"phases":[{},{"at":11},{"at":12}]}
    r.times.clear()
    bad_end(r,b,p,selected,c,simple,m)
    if r.times!=[11,10]:
        raise ValueError("missing-endpoint control did not lose the upper-bound query")
    bad_payload=scheduling(root,("challenge, sample, payload)","challenge, sample, challenge)"))
    try:
        bad_payload(r,b,p,selected,c,simple,m)
    except ValueError as exc:
        if str(exc)!="verifier input changed with time":
            raise
    else:
        raise ValueError("different-payload scheduling control admitted")
    return {"semantic_controls":["lose_last_second","change_exclusive_time_payload"],
            "legal_widths":331,"admitted_forwarding_positions":windows,"verifier_calls_observed":calls,
            "rejected_width":331,"recording_verifier":True}
