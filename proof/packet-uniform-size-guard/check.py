"""Replay the public six-channel wrapper, source correspondence and first-cut transfer."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import stage_guard as stage

HERE=Path(__file__).resolve().parent
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
PREFIX="proof/packet-uniform-size-guard/"
MUTATIONS={
    "unguarded_request_send":("gate","Input::InitiatorSend=>9<=data.first.len() && data.first.len()<=16401,","Input::InitiatorSend=>true,"),
    "crossed_response_send_cap":("gate","Input::ResponderSend=>10<=data.first.len() && data.first.len()<=61450,","Input::ResponderSend=>10<=data.first.len() && data.first.len()<=16401,"),
    "cut_unavailable_size_miss":("gate","if !within(ch,&data) && d.will_forward(ch,i)", "if !within(ch,&data)"),
    "drop_silent_policy_feedback":("gate","caller.observe(word,cmd,a,ans);","if ans.is_some() {caller.observe(word,cmd,a,ans);}"),
    "shorten_dummy_representation":("gate","Seq::new(n,|j:int| byte(r,j))","Seq::new((n-1) as nat,|j:int| byte(r,j))"),
    "discard_original_refusal_mass":("gate","Count::Cut=>r.cut.is_some()","Count::Cut=>false"),
    "lose_native_send_occurrence":("source","In::ReceiveResponse(v)|In::ReceiveRequest(v)|In::Request(v,_)|In::Response(v,_)=>Some(v@),",
        "In::ReceiveResponse(v)|In::ReceiveRequest(v)=>Some(v@), In::Request(_,_)|In::Response(_,_)=>None,"),
}

def require(test,message):
    if not test:raise ValueError(message)

def verus(v,out,entry,group,broken=False):
    dest=out/"guard.vir";lib=out/"libdriver_guard.rlib"
    name="driver_guard" if group=="gate" else "application_scheduler"
    cmd=[v,"--crate-name",name,"--crate-type","rlib" if group=="gate" else "lib","--no-cheating","--num-threads","1",
         "--rlimit","50","--triggers-mode","silent","--out-dir",out]
    if group=="gate" and not broken:cmd+=["--compile","--export",dest]
    if group=="source":cmd+=["--extern","driver_guard="+str(lib),"--import","driver_guard="+str(dest)]
    result=subprocess.run([*cmd,entry],cwd=out,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=result.stdout
    if broken:
        ok=result.returncode!=0 and re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?$',log,re.M) and re.search(
            r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed|invariant not satisfied)',log,re.M)
        require(ok and not re.search(r'resource limit|timed out|error\[E',log),"control driver did not reject theorem\n"+log)
    else:
        m=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        require(result.returncode==0 and m,"strict "+group+" proof failed\n"+log)
        return int(m[1])


def cv(root,where):
    # The public wrapper attaches to the same send/receive declarations as the exposed bounds.
    exposed=root/"proof/packet-exposed-integrity"
    parent=stage.load("guard_exposed_sources",exposed/"bounds.py")
    matched,text=parent.replay(root,where)
    game=(where/"packet.cv").read_text()
    assert sha256(game.encode()).hexdigest()==GAME
    checks=[
      "if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then",
      "get sent_counters(=side_index, =counter) in preparemsgfail else",
      "let plaintext = if_fun(secret_bit_I, plaintext_0, plaintext_1) in",
      "let ciphertext = enc(plaintext, empty_bitstring, T_i_send, counter_to_nonce(counter)) in",
    ]
    for role,raw,alt,fun,side,secret,key in (("init","plaintext_data_0","plaintext_data_1","request","is_initiator","secret_bit_I","T_i_send"),
            ("resp","plaintext_0","plaintext_1","response","is_responder","secret_bit_R","T_r_send")):
        party="i_N_init_parties" if role=="init" else "i_N_resp_parties"
        checks.extend((f"in(c_N_{role}_send_config, ({raw}: bitstring, use_original:bool, counter: counter_t));",
          f"let {alt} = if_fun(use_original, {raw}, dummy_{fun}(Zero({raw}))) in",
          f"prepare_msg((context,{side}, {party}), {secret}, {raw}, {alt}, counter, {key})",
          f"equation forall bytes:bitstring; Zero(dummy_{fun}(Zero(bytes))) = Zero(bytes)."))
    def check_source(s):
        require(all(s.count(c)==1 for c in checks),"different selected sender/guard bindings")
    check_source(game)
    for old,new in (("if_fun(secret_bit_I, plaintext_0, plaintext_1)","if_fun(secret_bit_I, plaintext_1, plaintext_0)"),
                    ("dummy_request(Zero(plaintext_data_0))","dummy_response(Zero(plaintext_data_0))")):
        changed=game.replace(old,new)
        try:check_source(changed)
        except ValueError:continue
        raise ValueError("accepted changed CV sender")
    return matched


def native(root,w,entry,source,v,rustc):
    sys.path.insert(0,str(root/"proof/packet-blind-work"))
    import fixtures
    def compile_(file,name,path):
        return fixtures.compile_pair(w,path,name,v,rustc,file)
    a=compile_(HERE/"vectors.rs","driver_guard",entry)
    results={}
    for line in a.splitlines():
        domain,bit,total,raw,guarded,refused=line.split()
        results.setdefault(domain,{})[bit]={"total":int(total),"ordinary_votes":int(raw),"guard_votes":int(guarded),"first_cut":int(refused)}
    require([(results["primary"][b]["total"],results["primary"][b]["ordinary_votes"],results["primary"][b]["guard_votes"],results["primary"][b]["first_cut"])
            for b in ("false","true")]==[(11,10,8,2),(11,10,3,7)],"unexpected paired toy policy")
    require([[results["tight"][b][k] for k in ("total","ordinary_votes","guard_votes","first_cut")]
             for b in ("false","true")]==[[9,0,0,0],[9,5,0,5]],"first-cut term did not attain the exact gap")
    template=(root/"proof/packet-schedule-resources/vectors.rs").read_text().replace("self.q.tick(op)","self.q.sized_tick(op)")
    z="fn apply(&mut self, call: Call, input: In) -> Out {"
    assert template.count(z)==1
    template=template.replace(z,z+'''
        match &input {
            In::Request(b,k)|In::Response(b,k)=>println!("{} {} {}",call.channel.port_name(),b.len(),k),
            _=>()
        }
    ''')
    template=template[:template.index('fn main() {')]+'''fn main(){ assert_eq!(fixture::mixed(false),[1,1,1,1,3,2,1]); }'''
    p=w/"source_vectors.rs";p.write_text(template)
    shutil.copyfile(root/"proof/noise-packets/application_scheduler_vectors.rs",w/"application_scheduler_vectors.rs")
    src=compile_(p,"application_scheduler",source)
    sends=[l.split() for l in src.splitlines()]
    require(len(sends)==2 and [r[0] for r in sends]==["c_N_init_send_config","c_N_resp_send_config"],"source fixture sends changed")
    return {"arms":results["primary"],"tight":results["tight"],"limit_controls_per_arm":12,
            "ordinary_registered_sends":[[ch,int(n),flag=="true"] for ch,n,flag in sends]}

def verify(root,v,rustc,w):
    parents={}
    for name,pin in stage.PARENTS.items():
        require(stage.digest(root/name)==pin,"changed receipt "+name)
        parents[name]=json.loads((root/name).read_text())
    for n in (stage.ROOT_EXPOSED,stage.ROOT_BLIND):
        for path,h in parents[n]["inputs_sha256"].items():
            require(stage.digest(root/path)==h,"changed ancestor "+path)
    environment="proof/ideal-attestation/packet_environment_evidence.json"
    require(stage.digest(root/environment)==parents[stage.ROOT_BLIND]["parents_sha256"][environment],"different original dispatch")
    for path,h in json.loads((root/environment).read_text())["inputs_sha256"].items():
        require(stage.digest(root/path)==h,"different typed packet source "+path)
    dummy=parents[stage.ROOT_DUMMY]
    for name in ("proof/noise-packets/length_dummy.rs","tee/boundary/src/packet_game.rs"):
        require(stage.digest(root/name)==dummy["source"]["inputs_sha256"][name],"changed role-specific codec")
    tools={key:stage.digest(v.parent/key) for key in parents[stage.ROOT_EXPOSED]["tools_sha256"]}
    require(tools==parents[stage.ROOT_EXPOSED]["tools_sha256"]==parents[stage.ROOT_BLIND]["tools_sha256"],"different proof worker")
    paths={"gate":stage.guarded(w,root),"source":stage.scheduler(w,root)}
    strict={group:verus(v,w,entry,group) for group,entry in paths.items()}
    runtime=w/"runtime";runtime.mkdir()
    fixture=native(root,runtime,paths["gate"],paths["source"],v,rustc)
    for label,(group,old,new) in MUTATIONS.items():
        dst=paths[group];original=dst.read_text()
        require(original.count(old)==1,"missing control site "+label)
        dst.write_text(original.replace(old,new))
        try:verus(v,w,dst,group,True)
        finally:dst.write_text(original)
    observed=w/"cv";observed.mkdir()
    bindings=cv(root,observed)
    prev=parents[stage.ROOT_EXPOSED]
    require(bindings==prev["cv_bindings"] and prev["selected_game_sha256"]==GAME,"different four intermediate games")
    envelope=prev["worked"]["totals"]["source_sized"]
    require(envelope["weighted_ideal_units"]==156336 and envelope["denominator"]==2**106,"different metered upper")
    return {"schema":"packet-uniform-size-guard-v1","selected_game_sha256":GAME,"parents_sha256":stage.PARENTS,
            "tools_sha256":tools,"strict":strict,"verus_controls":sorted(MUTATIONS),
            "cv_controls":["reverse_hidden_branches","cross_request_dummy"],"verified_intermediate_games":[x["game"] for x in bindings.values()],
            "source_envelope":envelope,"fixture":fixture,
            "ranges":{"request_send":[9,16401],"response_send":[10,61450],"request_open":[25,16417],"response_open":[26,61466],
                      "first_payload":[16,16],"second_payload":[16,16]},
            "scope":{"guard_is_common_and_online":True,"reads_payload_contents_for_gate":False,"original_ineligible_refusals_preserved":True,
                     "one_refusal_charge_per_original_execution":True,"source_association_is_per_wire":True,
                     "one_middle_packet_term":True,"arbitrary_original_cut_masses":None,
                     "deployment_workload_or_advantage":None,"caller_runtime_and_original_block_advantages":None},
            "inputs_sha256":{PREFIX+p.name:stage.digest(p) for p in sorted(HERE.iterdir()) if p.suffix in (".md",".rs",".py")}}

def main():
    if not __debug__:raise RuntimeError("source staging requires normal Python assertions")
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--sources",type=Path,default=HERE.parents[1]);a.add_argument("--verus",type=Path,required=True)
    a.add_argument("--rustc",default="rustc");a.add_argument("--write",action="store_true");args=a.parse_args()
    with tempfile.TemporaryDirectory(prefix="uniform-guard-") as w:data=verify(args.sources.resolve(),args.verus.resolve(),args.rustc,Path(w))
    now=json.dumps(data,sort_keys=True,indent=2)+"\n";out=HERE/"evidence.json"
    if args.write:out.write_text(now)
    else:require(out.read_text()==now,"changed selected receipt")
    print(stage.digest(out))
if __name__=="__main__":main()
