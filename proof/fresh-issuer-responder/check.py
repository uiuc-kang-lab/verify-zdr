#!/usr/bin/env python3
"""Replay one monitored service start through the actual protected responder path."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
BASE=Path("proof/ideal-attestation")
PARENT=Path("proof/fresh-issuer-coverage")


def module(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def once(text,old,new):
    if text.count(old)!=1:
        raise ValueError("ambiguous source interval: "+old)
    return text.replace(old,new)


def stage(root,work):
    fresh=module(root/PARENT/"check.py","frozen_fresh")
    src=work/"src"; shutil.copytree(root/"tee/boundary/src",src,dirs_exist_ok=True)
    sub=work/"fresh";sub.mkdir(exist_ok=True)
    fresh.stage(root,sub)
    for name in ("issuer","coverage","setup","book","mass"):
        body=(sub/(name+".rs")).read_text()
        if name=="issuer":
            # Strengthen erased result information available in the previous
            # public helper. Its existing form() implementation supplies it.
            body=once(body,"r.issue.offered.claim.challenge==challenge,","""r.issue.offered.claim.challenge==challenge
            && r.issue.offered.claim.key==key && r.issue.offered.claim.deployment==deployment
            && r.issue.offered.claim.request==request && r.issue.offered.claim.response==response
            && r.issue.offered.claim.context==context,""")
            body=once(body,"None => !(out.0 is Offered),","""None => !(out.0 is Offered) &&
            crate::provider::failed_call(requested::<I>(context,challenge,key,deployment,request,response),old(i).activity(),final(i).activity()),""")
            body="use alloc::{vec,vec::Vec};\n"+body.replace("pub mod pe {use vstd::prelude::*;","pub mod pe {use alloc::vec::Vec; use vstd::prelude::*;")
        (src/(name+".rs")).write_text(body)
    lib=src/"lib.rs";lib.write_text(lib.read_text()+"\nextern crate self as confined_boundary;\npub mod issuer;pub mod coverage;pub mod setup;pub mod book;pub mod mass;pub mod provider;\n")
    shutil.copyfile(HERE/"provider.rs",src/"provider.rs")
    server=src/"server.rs"; text=server.read_text()
    start=text.split("pub fn start<P:Primitives>",1)[1].split("\n}\n}",1)[0]
    body="{\n"+start.split("\n{\n",1)[1]+"\n}"
    # Resolve the ordinary generic calls on this concrete issuer adapter.
    concrete="crate::provider::Provider::<S,I,A,N>"
    specialized=body.replace("P::",concrete+"::")
    specialized=once(specialized,"    if !offer::valid_limits","    proof {let b=primitives.issuer.activity(); assert(b.take(b.len() as int) =~= b);}\n    if !offer::valid_limits")
    specialized=once(specialized,"    let state=match primitives.build_responder","    let ghost generated_private=private;\n    let state=match primitives.build_responder")
    specialized=once(specialized,"    Some(Started {","""    proof {
        let r=primitives.returned@.unwrap();
        assert(r.observed::<I,A>());
        assert(crate::provider::Provider::<S,I,A,N>::issued(evidence@,binding));
        let s=Started{state,key,binding,deployment:*deployment,request,response,evidence};
        assert(S::keypair(generated_private,s.session().key));
        assert(s.valid());
        assert(bound::<crate::provider::Provider<S,I,A,N>>(s,challenge,deployment,request,response));
        assert(s.session().key==r.issue.offered.claim.key && s.session().binding==r.issue.offered.claim.binding);
        assert forall|wire:Seq<u8>| #[trigger] s.encoded(wire) implies wire.skip(176)==r.issue.offered.bytes@.skip(176) by {
            assert(wire.skip(176) =~= wire.subrange(176,wire.len() as int));
        }
    }
    Some(Started {""")
    server.write_text(text+"\nuse crate::issuer::Issuer as _;\nverus! {\n"+(HERE/"start.rs.in").read_text()+specialized+"\n}\n")
    flight(root,src)
    lib.write_text(lib.read_text()+"pub mod application;\n")
    shutil.copyfile(HERE/"application.rs",src/"application.rs")
    lib.write_text(lib.read_text()+"pub mod noise;\n")
    shutil.copyfile(HERE/"noise.rs",src/"noise.rs")
    return lib


def cmd(verus):return [str(verus),"--crate-type=lib","--crate-name","confined_boundary","--num-threads","1","--triggers-mode","silent","--rlimit","30"]


def flight(root,src):
    helper=module_without_base(root/BASE/"check_prelude.py")
    original=(root/"tee/boundary/src/effects.rs").read_text()
    body=original.split("pub fn serve<I:Io,P:",1)[1].split("pub fn connect<I:Io,P:",1)[0]
    first="    let mut challenge=[0u8;32];"
    last="    let count=match read_frame(io,incoming,61440+26)"
    body=body[body.index(first):body.index(last)]
    write="    let emitted=emit::<I,ServerTransport<P>>(io,&offer_buffer"
    end="    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n"
    if not body.endswith(end):raise ValueError("service final flush changed")
    parts=(body[:body.index(write)],body[body.index(write):-len(end)],end)
    template=(root/BASE/"prelude.rs.in").read_text()
    for marker,data in zip(helper.MARKERS,parts,strict=True):
        template=once(template,marker,data)
    template=once(template,"    pub closed spec fn release(","    pub closed spec fn source(&self)->P {self.provider}\n    pub closed spec fn release(")
    template=once(template,"ensures epoch.release()==deployment","ensures epoch.source()==provider,epoch.release()==deployment")
    original_respond=template.split("\npub fn respond<I:Io,P:server::Primitives>",1)[1]
    algorithm="{\n"+original_respond.split("\n{\n",1)[1].rsplit("\n}\n}",1)[0]
    algorithm=algorithm.replace("ServerTransport<P>","ServerTransport<Provider<S,J,A,N>>").replace("::<P>","::<Provider<S,J,A,N>>")
    algorithm=once(algorithm,"    let deployment=&approved;","""    let ghost before=primitives.issuer.activity();
    let ghost draw:Option<[u8;32]>=None;
    proof { assert(before.take(before.len() as int) =~= before); }
    let deployment=&approved;""")
    algorithm=once(algorithm,"    let started=match server::start(","""    let ghost draw=Some(challenge);
    primitives.configuration.nonce=challenge;
    primitives.configuration.fields=*deployment;
    primitives.configuration.req=maximum_request;
    primitives.configuration.rsp=maximum_response;
    proof{
       assert(challenge@.take(32) =~= challenge@);assert(io.received()==initial_input+frame(challenge@));
       let base_read=io.received();
       assert(base_read.take(base_read.len() as int) =~= base_read);
       assert forall|tail:Seq<u8>| #[trigger] prefix(base_read,base_read+tail) by {
           assert((base_read+tail).take(base_read.len() as int) =~= base_read);
       }
    }
    let started=match server::start_observed(""")
    algorithm=once(algorithm,"    let ghost offered=started;","""    let ghost r=primitives.returned@.unwrap();
    let ghost offered=started;""")
    algorithm=once(algorithm,"    proof { assert(server_offer_origin", """    proof {
        server::offered_binding::<Provider<S,J,A,N>>(offered,&challenge,deployment,maximum_request,maximum_response,offer_bytes);
        assert(offered.encoded(offer_bytes));
        assert(offer_bytes.subrange(4,36)==r.issue.offered.claim.key@ && offer_bytes.skip(176)==r.issue.offered.bytes@.skip(176));
    }
    proof { assert(server_offer_origin""")
    algorithm=once(algorithm,"        let wire=frame(challenge@)","""        assert(connected(r,transport,events[0].bytes(),events[1].bytes()));
        let wire=frame(challenge@)""")
    algorithm=re.sub(r'return (Report \{result:Err\((?:Error::Protocol|e)\),events:Ghost\(events\)\})',
                     r'return Run{report:\1,audit:Ghost(cut(primitives,before,draw))}',algorithm)
    algorithm=once(algorithm,"    Report{result:Ok(Established{transport}),events:Ghost(events)}",
                   "    Run{report:Report{result:Ok(Established{transport}),events:Ghost(events)},audit:Ghost(cut(primitives,before,draw))}")
    addition="\nuse crate::{issuer::{Issuer,IssueEvent,Return},provider::Provider,nitro_client::{Authority,Initiator}};\n"
    part=(HERE/"flight.rs.in").read_text()+algorithm
    # Additional definitions remain inside the original measured_prelude module.
    template=template.rstrip()
    assert template.endswith("}\n}")
    template=template[:-3]+"}\n"+addition+"verus! {\n"+part+"\n}\n}\n"
    (src/"effects.rs").write_text(original+"\n"+template)


def module_without_base(path):
    import ast,types
    tree=ast.parse(path.read_text())
    [markers]=[n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id=="MARKERS" for x in n.targets)]
    return types.SimpleNamespace(MARKERS=ast.literal_eval(markers.value))

PARENTS={
    "proof/fresh-issuer-coverage/evidence.json":"73d41be81097b387dff6f364ec74c70143f45e82701aea8bf35fcbe405254732",
    "proof/ideal-attestation/prelude-evidence.json":"2e324fadefef65922ca3d6f885ccdc164a88d836beeda94700ed3f759e207ab5",
}
# Each control changes only the monitored article or the concrete specialization.
CONTROLS=[
    ("unrelated_noise_public_key","noise","noise","generate","Some(p)=>nk::generate_keypair(p)","Some(p)=>match nk::generate_keypair(p){Some((k,_))=>Some((k,[0;32])),None=>None}"),
    ("swap_concrete_traffic_key","noise","noise","authorized_channel","P::seal_model(t.send_key(),0,Seq::empty(),plain)","P::seal_model(t.receive_key(),0,Seq::empty(),plain)"),
    ("use_another_constructor_key","server","server","start_observed","primitives.build_responder(private,&key,&binding)","primitives.build_responder(private,&[0;32],&binding)"),
    ("issue_for_another_key","provider","provider","evidence","&self.authority,m.context,m.nonce,pending.key","&self.authority,m.context,m.nonce,[0;32]"),
    ("issue_for_another_context","provider","provider","evidence","&self.authority,m.context,m.nonce,pending.key","&self.authority,m.context.wrapping_add(1),m.nonce,pending.key"),
    ("skip_record_of_denial","provider","issuer","issue_and_audit","after==before+denied_event(c) || ",""),
    ("retain_after_partial_final_flush","effects","effects::measured_prelude","respond_observed",
     "    if let Err(e)=emitted.result { return Run{report:Report {result:Err(e),events:Ghost(events)},audit:Ghost(cut(primitives,before,draw))}; }\n    Run{report:Report{result:Ok",
     "    Run{report:Report{result:Ok"),
    ("substitute_handshake_reply","effects","effects::measured_prelude","respond_observed","io,&second,48,Ghost(Emission::Public","io,&[0;48],48,Ghost(Emission::Public"),
    ("credit_an_earlier_epoch","application","application","fresh_to_responder","assert(x.returned[j]==earlier[j]);Source::Earlier(j)","assert(x.returned[j]==earlier[j]);Source::LocalRetained"),
    ("credit_a_stopped_epoch_with_transport","application","application","fresh_to_responder","else { Source::LocalStopped }","else { Source::LocalRetained }"),
    ("assume_all_generations_distinct","application","application","exclusive","(#[trigger]earlier[j]).issue.offered.claim.key@!=x.test.approval.unwrap().0.key@","(#[trigger]earlier[j]).issue.offered.claim.key@==earlier[j].issue.offered.claim.key@"),
    ("identify_two_unordered_epochs","application","application","wrong_epoch","a.cap().slot!=b.cap().slot || coverage::prefix(a.cap().after,b.cap().before)","true"),
]


def invocation(args,work):
    p=subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=1000,env=os.environ|{"RUST_MIN_STACK":"67108864"})
    return p.returncode,p.stdout+p.stderr


def strict(args,work):
    rc,log=invocation(args,work)
    count=re.search(r"^verification results:: (\d+) verified, 0 errors\s*$",log,re.M)
    if rc or not count or "partial verification" in log: raise ValueError(log[-9000:])
    return int(count[1])


def rejected(lib,work,flags,case):
    name,file,module_name,function,old,new=case
    path=lib.parent/(file+".rs");src=path.read_text()
    if file=="server":begin=src.index("pub fn start_observed")
    elif file=="effects":begin=src.index("pub fn respond_observed")
    else:begin=0
    path.write_text(src[:begin]+once(src[begin:],old,new))
    try:
        select=["--verify-only-module",module_name]
        if module_name not in ("provider","application"):
            select+=["--verify-function","*"+function]
        rc,log=invocation([*flags,*select,lib],work)
    finally:path.write_text(src)
    where=lib.parent/(module_name.split("::")[0]+".rs");text=where.read_text()
    # Mutations at the target can shift its row numbers by one.
    match=re.search(r'\bfn '+function+r'\b',text);start=text.count("\n",0,match.start())+1
    next_fn=re.search(r'\n\s*(?:pub\s+)?(?:open\s+spec\s+|closed\s+spec\s+|proof\s+)?fn\s+',text[match.end():])
    end=text.count("\n",0,match.end()+next_fn.start())+2 if next_fn else len(text.splitlines())+1
    loc=[int(n) for n in re.findall(re.escape(where.name)+r":(\d+):",log)]
    if (not rc or not re.search(r"^error: (requires not satisfied|postcondition not satisfied|precondition not satisfied|assertion failed)",log,re.M)
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
            or not any(start<=n<=end for n in loc)
            or re.search(r"error\[E|timed? ?out|rlimit|resource limit|internal error",log,re.I)):
        raise ValueError(name+": "+log[-4500:])
    return module_name+"::"+function


def native(verus,rustc,work):
    args=[rustc,"--edition=2021","--extern",f"confined_boundary={work}/libconfined_boundary.rlib",
          "--extern",f"vstd={verus.parent}/libvstd.rlib","-L",f"dependency={work}","-L",f"dependency={verus.parent}"]
    rc,log=invocation([*args,"-o",work/"vectors",HERE/"vectors.rs"],work)
    if rc:raise ValueError(log[-4300:])
    rc,log=invocation([work/"vectors"],work)
    if rc or log.strip()!="1002 paired ordinary and monitored prefix cases":raise ValueError(log)
    return 1002


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def qualification(root,verus,rustc,count,controls,comparisons):
    for name,digest in PARENTS.items():
        if sha(root/name)!=digest:raise ValueError("changed parent: "+name)
    old=json.loads((root/"proof/fresh-issuer-coverage/evidence.json").read_text())
    tools={k:sha(verus.parent/k) for k in old["tools_sha256"]}
    if tools!=old["tools_sha256"]:raise ValueError("changed verifier")
    index={str(p.relative_to(root)):sha(p) for p in sorted((root/"tee/boundary/src").rglob("*.rs"))}
    tree=hashlib.sha256(json.dumps(index,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    if tree!=old["production_boundary_tree_sha256"]:raise ValueError("changed production boundary")
    prelude=json.loads((root/BASE/"prelude-evidence.json").read_text())
    for name in ("prelude.rs.in","check_prelude.py","effects.rs"):
        path=root/("tee/boundary/src" if name=="effects.rs" else BASE)/name
        if sha(path)!=prelude["source_sha256"][name]:raise ValueError("changed predecessor source: "+name)
    for n,d in old["inputs_sha256"].items():
        if sha(root/n)!=d:raise ValueError("changed fresh witness: "+n)
    names=("proof/ideal-attestation/prelude.rs.in","proof/ideal-attestation/check_prelude.py","tee/boundary/src/effects.rs","tee/boundary/src/server.rs","tee/src/channel.rs","tee/src/noise.rs","tee/boundary/src/noise_nk.rs")
    inputs={n:sha(root/n) for n in names}
    inputs.update({f"proof/fresh-issuer-responder/{n}":sha(HERE/n) for n in
                  ("check.py","provider.rs","start.rs.in","flight.rs.in","application.rs","vectors.rs","noise.rs")})
    return {"schema":"fresh-issuer-responder/v1","parents_sha256":PARENTS,"strict_join":count,
            "tools_sha256":tools,"rustc_sha256":sha(rustc),"inputs_sha256":inputs,
            "production_boundary_tree_sha256":tree,"semantic_controls":controls,
            "native":{"paired_prefix_cases":comparisons,"input_lengths":89,"output_cuts":235,
                      "key_slot_pairs":[[41,2],[41,7],[63,12]],"documents":"invalid public marker bytes"},
            "scope":{"provider":"server::Primitives generate and build_responder; restricted authorize and issue",
                     "public_caller":"effects::measured_prelude::respond_observed","concrete_channel":"noise::authorized_channel","noise_constructor":"noise_nk::generate_keypair -> noise_nk::Handshake::responder","client":"application::approve -> setup::test_offer -> client::approve",
                     "join":"application::fresh_to_responder","exclusive":"application::exclusive","epoch_separation":"application::wrong_epoch",
                     "alternatives":["earlier authenticated return","local return without transport","local returned retained server transport"],
                     "issuer_prefix":["unchanged","denied","missing","malformed","returned"],
                     "context":"trusted provisioning label","key":"actual generate -> build_responder -> authorized claim",
                     "partial_final_flush_has_retained_handle":False,"requires_distinct_random_keys":False,
                     "native_successful_attestation_observed":False,"production_issuer_granted":False,
                     "concurrent_deployment_probability":None}}


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--root",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"),required=not os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",type=Path)
    a=parser.parse_args();root=a.root.resolve();v=a.verus.resolve()
    rustc=a.rustc or Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    with tempfile.TemporaryDirectory(prefix="fresh-responder-") as tmp:
        w=Path(tmp);lib=stage(root,w);flags=cmd(v)
        count=strict([*flags,"--no-cheating","--compile","--out-dir",w,lib],w)
        print(f"joined source: {count} verified",file=sys.stderr,flush=True)
        comparisons=native(v,rustc,w)
        print(f"paired native comparisons: {comparisons}",file=sys.stderr,flush=True)
        controls={}
        for case in CONTROLS:
            controls[case[0]]=rejected(lib,w,flags,case)
            print("rejected "+case[0],file=sys.stderr,flush=True)
        print(json.dumps(qualification(root,v,rustc,count,controls,comparisons),indent=2,sort_keys=True))
if __name__=="__main__":main()
