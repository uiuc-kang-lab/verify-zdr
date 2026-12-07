"""Price the signed two-input hash collision games against SHA-256 compression."""
import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PARENT="proof/packet-hkdf-prf/evidence.json"
PIN="63c1309a029d875c45717836b088b8db1bd903943c5ecda5a6745551ed4858d7"
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
FIPS_MAX=(1<<61)-1
SPACE=1<<256
ROWS={3:(54,13),8:(34,9),9:(31,8),11:(27,6),15:(13,4),16:(11,3),17:(10,2),
      20:(81,18),27:(94,23),28:(92,22),29:(91,21),31:(118,31),32:(116,30),33:(115,29)}
REAL="fixed-public-FIPS-SHA256-compression-collision"
TRANSFER="real-minus-random-compression-collision-event"
SCOPE="all submitted ordered bitstring pairs at this signed time; public key and preprocessing included"

def need(ok,why):
    if not ok:raise ValueError(why)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def module(name,path):
    s=importlib.util.spec_from_file_location(name,path);o=importlib.util.module_from_spec(s);s.loader.exec_module(o);return o

def predecessor(root):
    need(sha(root/PARENT)==PIN,"different HKDF parent")
    record=json.loads((root/PARENT).read_bytes())
    for name,h in record["inputs_sha256"].items():need(sha(root/name)==h,"different predecessor "+name)
    h=module("prior_packet_hash_hkdf",root/"proof/packet-hkdf-prf/price_hkdf.py")
    traffic,old,p=h.predecessor(root)
    return h,traffic,old,p

def blocks(n):return (n+72)//64

def work(left,right):
    for n in (left,right):need(type(n) is int and 32<=n<=FIPS_MAX,"invalid complete FIPS message length")
    calls=blocks(left)+blocks(right)
    return {"submitted_bytes":left+right,"compression_calls":calls,"padded_block_bytes":64*calls,
            "compression_input_bytes":96*calls,"sha256_rounds":64*calls}

def ideal(q):
    need(type(q) is int and q>=0,"expected a natural query count")
    return min(Fraction(1),Fraction(q*(q-1),2*SPACE))

def alias_hashes(env):
    source=env["source"];risk,rt=source.modules(env["root"])
    args,_,_,_,caps=source.workload(env["scenario"]["workload"],risk)
    _,aliases=rt.domain(*args)
    rows={}
    for alias in ["time_"+str(n) for _,n in ROWS.values()]+["time_1"]:
        calls=[]
        for poly,tree in aliases[alias]:
            atoms=[a for a in rt.atoms(tree) if a.startswith("time(hash,")]
            if not atoms:continue
            need(tree==("atom",atoms[0]),"hash time inside unsupported maximum")
            n=rt.polynomial_value(poly,caps)
            need(n>=0,"negative hash count")
            atom=atoms[0];group=atom=="time(hash, length(G_to_bitstring))"
            calls.append({"coefficient":poly,"calls":n,"atom":atom,
                          "blocks_if_group_encoded_32_bytes":2*n if group else None})
        rows[alias]=calls
    return rows

def plan(p,env):
    sheet=env["sheet"];need(sheet["game_sha256"]==GAME,"different signed packet process")
    out=[];aliases=alias_hashes(env)
    for i,(g,n) in ROWS.items():
        x=sheet["leaves"][i];t,=x["arguments"];alias=f"time_{n}"
        need(x["leaf"]==i and x["primitive"]=="P_hash" and x["original_call"]==f"P_hash({alias})"
             and t["argument"]==alias and t["kind"]=="time" and x["coefficient"]==2 and x["source_value"] is None,
             "different signed hash position")
        row={"leaf":i,"game":g,"original_call":x["original_call"],"time":alias,"time_upper":t["upper"],"weight":2,"hash_work_already_in_signed_time":aliases[alias],
             "fips_validator_ceiling":work(FIPS_MAX,FIPS_MAX),"initial_distinct_queries_upper":None}
        row["domain_sha256"]=p.digest([PIN,env["domain"],x["scope_sha256"],row]);out.append(row)
    return out

def template(rows):return [{"leaf":r["leaf"],"domain_sha256":r["domain_sha256"],"claim":None} for r in rows]

def accepted(p,env,row,item):
    p.fields(item,("leaf","domain_sha256","claim"))
    need(type(item["leaf"]) is int and item["leaf"]==row["leaf"] and item["domain_sha256"]==row["domain_sha256"],"different collision leaf")
    c=item["claim"]
    if c is None:return None
    p.fields(c,("kind","scope","unit","prior_distinct_upper","candidate_bytes_upper","through_queries","through_time",
              "overhead_upper","upper","scope_evidence_sha256","budget_evidence_sha256","overhead_evidence_sha256",
              "advantage_evidence_sha256"))
    need(c["scope"]==SCOPE and c["kind"] in (REAL,TRANSFER) and c["unit"]==env["scenario"]["time_unit"],
         "wrong collision scope, primitive or time unit")
    for name in ("scope","budget","overhead","advantage"):p.identifier(c[name+"_evidence_sha256"])
    need(row["time_upper"] is not None,"unpriced signed collision time")
    need(type(c["candidate_bytes_upper"]) is list and len(c["candidate_bytes_upper"])==2,"two candidate bounds required")
    used=work(*c["candidate_bytes_upper"]);prior=p.natural(c["prior_distinct_upper"])
    q=prior+used["compression_calls"]
    need(p.natural(c["through_queries"])>=q,"previous queries and both verification passes must be covered")
    need(p.rational(c["through_time"])>=p.rational(row["time_upper"])+p.rational(c["overhead_upper"]),"insufficient total tester time")
    bound=p.probability(c["upper"])
    if c["kind"]==TRANSFER:bound=min(Fraction(1),bound+ideal(q))
    return bound

def evaluate(pre,env,fees=None,certificate=None,privacy=None,hkdf=None,hashes=None,target="1"):
    h,traffic,old,p=pre
    rows=plan(p,env);items=template(rows) if hashes is None else hashes
    need(type(items) is list and len(items)==len(rows),"exactly fourteen collision positions required")
    before=h.evaluate(traffic,old,p,env,fees,certificate,privacy,hkdf,target)
    basis=p.plan(env,fees);cert=deepcopy(certificate) if certificate is not None else p.blank(basis)
    roots={r["leaf"]:r for r in basis["leaves"]};slots={c["leaf"]:c for c in cert["claims"]}
    for row,it in zip(rows,items,strict=True):
        upper=accepted(p,env,row,it)
        if upper is None:continue
        i=row["leaf"];prev=next(x["signed_leaf_upper"] for x in before["leaf_charges"] if x["leaf"]==i)
        if prev is not None and Fraction(prev)<=upper:continue
        base=roots[i];need(base["primitive"]=="P_hash","different original primitive")
        slots[i]["claim"]={"domain_sha256":base["domain_sha256"],"evidence_sha256":p.digest([PIN,row,it]),
             "orientations":"both_signed_orientations","upper":str(upper),
             "through":[{"argument":a["argument"],"maximum":a["required"]} for a in base["axes"]]}
    out=h.evaluate(traffic,old,p,env,fees,cert,privacy,hkdf,target);out["sha256_collision_testers"]=rows
    return out

def main():
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("mode",choices=("plan","template","evaluate"))
    c.add_argument("scenario",type=Path);c.add_argument("--sources",type=Path,default=HERE.parents[1])
    for key in ("fees","certificate","privacy","hkdf","hashes"):c.add_argument("--"+key,type=Path)
    c.add_argument("--target",default="1");a=c.parse_args()
    root=a.sources.resolve();pre=predecessor(root);p=pre[-1];env=p.environment(root,p.load_json(a.scenario));rows=plan(p,env)
    def optional(f):return p.load_json(f) if f else None
    out=evaluate(pre,env,*(optional(f) for f in (a.fees,a.certificate,a.privacy,a.hkdf,a.hashes)),a.target) if a.mode=="evaluate" else (rows if a.mode=="plan" else template(rows))
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=="__main__":main()
