"""Compose native field requests and retained pool capacity over every width."""
import subprocess


def require(ok,why):
    if not ok:raise ValueError(why)


def peaks(events):
    marks=[]; live=0; peak=0; depth=0
    for op in events:
        if op=="S":marks.append(live);depth=max(depth,len(marks))
        elif op=="G":require(bool(marks),"borrow outside frame");live+=1;peak=max(peak,live)
        elif op=="E":live=marks.pop()
        else:raise ValueError("unknown pool operation")
    require(not marks and not live,"unbalanced field return")
    return peak,depth


def verify(solver,shapes,change=None):
    field="ossl_ec_GFp_mont_field_"
    mul,sqr,enc=[shapes[field+k] for k in ("mul","sqr","encode")]
    # In the batch's own frame the generator reverse call targets slot 1.
    # Its width can be any compatible pair. Then the known three-word
    # generator reciprocal is squared into slot 0 in the final pass.
    require(all([v for role,v in requests if role=="output"]==[6] for _,requests in mul.values()),
            "reverse output reserve")
    events,demands=sqr["3/3"]
    records,indexes=peaks(events)
    require(events=="SGSGEE" and demands==[["product",6],["product",12],["output",6]],"generator square schedule")
    work={role:n for role,n in demands}
    inputs=dict(product=work["product"],lambda_slot=work["output"],work=6)
    if change=="eleven_word_product":inputs["product"]=11
    if change=="one_free_record":records=1
    lines=["(set-logic QF_LIA)"]
    caps={}
    def define(name,expr,sort="Int"):
        lines.append(f"(define-fun {name} () {sort} {expr})");return name
    for k in ("x","y","z",*inputs):
        value=f"initial_{k}";caps[k]=value
        lines.extend([f"(declare-const {value} Int)",f"(assert (>= {value} {inputs.get(k,0)}))"])
    growth=[];enough=[];cost=[]
    sequence=[(enc,"lambda_slot"),(mul,"z"),(sqr,"work"),(mul,"x"),(mul,"work"),(mul,"y")]
    for i,(routes,dst) in enumerate(sequence):
        choices=sorted({(op,tuple((role,n) for role,n in req)) for op,req in routes.values()})
        condition=f"route_{i}"
        lines.extend([f"(declare-const {condition} Int)",f"(assert (and (<= 0 {condition}) (< {condition} {len(choices)})))"])
        for j,(op,req) in enumerate(choices):
            p,d=peaks(op)
            enough.append(f"(=> (= {condition} {j}) (and (<= {p} {records}) (<= {d} {indexes})))")
            require(req[-1]==("output",6) and all(k=="product" for k,n in req[:-1]) and len(req)<=3,
                    "native moved-buffer requests")
        for step in range(3):
            role="product" if step<2 else dst
            old=caps[role]
            want="6" if step==2 else "0"
            if step<2:
                for j,(_,req) in reversed(list(enumerate(choices))):
                    n=req[step][1] if step<len(req)-1 else 0
                    want=f"(ite (= {condition} {j}) {n} {want})"
            width=define(f"want_{i}_{step}",want)
            move=define(f"growth_{i}_{step}",f"(< {old} {width})","Bool")
            if role in ("x","y","z"):
                enough.append(f"(=> {move} (= {width} 6))")
                growth.append(f"(ite {move} 1 0)");cost.append(f"(ite {move} (* 8 {width}) 0)")
            else:
                enough.append(f"(not {move})")
            caps[role]=define(f"installed_{i}_{step}",f"(ite {move} {width} {old})")
    total=define("growth_requests","(+ "+" ".join(growth)+")")
    bytecount=define("requested_bytes","(+ "+" ".join(cost)+")")
    missing="(+ "+" ".join(f"(ite (< initial_{c} 6) 1 0)" for c in ("x","y","z"))+")"
    bound=2 if change=="two_coordinates" else 3
    claim="(and "+" ".join([*enough,f"(= {total} {missing})",f"(<= {total} {bound})",f"(= {bytecount} (* 48 {total}))"])+")"
    def run(assertion,expected):
        r=subprocess.run([solver,"-in"],input="\n".join([*lines,f"(assert {assertion})","(check-sat)"]),
                         text=True,capture_output=True,check=True,timeout=40)
        require(r.stdout.strip()==expected,"field resource bound")
    run("true","sat")
    run("(not "+claim+")","sat" if change else "unsat")
    if not change:
        for n in range(4):run(f"(= {total} {n})","sat")
    return dict(warmed_record_words=[inputs["lambda_slot"],inputs["work"],inputs["product"],0],
                warmed_relative_record_count=2+records,warmed_relative_frame_count=1+indexes,
                maximum_coordinate_growth_requests=bound,bytes_per_coordinate_request=48,
                maximum_post_draw_limb_bytes=3*48,draw_destination_growth_requests=0,
                requests_equal_number_of_undersized_coordinates=True)
