#!/usr/bin/env python3
"""Replay the issued-game dispatcher, history lookup and native Noise fixtures."""
import json
import os
from pathlib import Path
import re
import tempfile

import check_interleaved as interleaved
import issued_input_schema as schema
from issued_game import generate
from check_retained_wire import ROOT, base, command, epoch, source_tree
from stage_issued_keys import HERE, once, stage

DRIVER = HERE/"interleaved-evidence.json"
BOUNDARY = HERE/"issued-keys-evidence.json"
SOURCE = HERE/"wire_origin.rs"
SUPPLEMENT = HERE/"wire_origin_schedule.rs.in"
FIXTURE = HERE/"wire_origin_vectors.rs"
INPUTS = HERE/"issued_inputs.rs"
OUTPUTS = HERE/"issued_outputs.rs"
PUBLIC = HERE/"issued_public.rs"
FRAME = ROOT/"proof/noise-packets/application_frame.rs"
WIRE_GAME = HERE/"wire-origin-game-evidence.json"


def vectors(work, driver):
    selected = work/"boundary"
    selected.mkdir()
    stage(selected)
    if source_tree(selected/"src") != json.loads(BOUNDARY.read_bytes())["staged_boundary_sha256"]:
        raise ValueError("different issued-key boundary")
    epoch.package(work,selected)
    for name,source in (("query_driver",driver),("wire_origin",SOURCE),("issued_inputs",INPUTS),
                        ("application_frame",FRAME),("issued_outputs",OUTPUTS)):
        directory = work/name
        directory.mkdir()
        dependency = json.dumps(str(ROOT/".tools/verus-source/source/vstd"))
        manifest = f'''[package]
name="{name}"
version="0.1.0"
edition="2021"
[lib]
path={json.dumps(str(source))}
[dependencies]
vstd={{path={dependency}}}
'''
        if name in ("wire_origin","issued_inputs","issued_outputs"):
            manifest += 'query_driver={path="../query_driver"}\n'
        if name in ("issued_inputs","issued_outputs"):
            manifest += 'wire_origin={path="../wire_origin"}\n'
        if name=="issued_outputs":
            manifest += ('issued_inputs={path="../issued_inputs"}\napplication_frame={path="../application_frame"}\n'
                         'confined-boundary={path="../boundary"}\n')
        (directory/"Cargo.toml").write_text(manifest)
    manifest = work/"Cargo.toml"
    manifest.write_text(once(manifest.read_text(),str(epoch.VECTORS),str(FIXTURE))
                        +'query_driver={path="query_driver"}\nwire_origin={path="wire_origin"}\n'
                        +'issued_inputs={path="issued_inputs"}\nissued_outputs={path="issued_outputs"}\napplication_frame={path="application_frame"}\n[features]\nissued-inputs=[]\nissued-outputs=["issued-inputs"]\n')
    build = ["cargo","build","--offline","--release","--target-dir",work/"target","--bin","measured-handshake-vectors"]
    binary = work/"target/release/measured-handshake-vectors"
    observations = {}
    for key,args in [("normalized",[]),("addressed_tuples",["--features","issued-inputs"]),
                     ("issued_replies",["--features","issued-outputs"])]:
        command(build+args,work)
        observations[key] = command([binary],work).strip()
        expected = "14 Snow schedules, 180 issued-game calls"
        if key=="issued_replies":
            expected += "\n270 host write cuts, 106 external flush cuts, 6 terminal fault schedules"
        if observations[key]!=expected:
            raise ValueError("unexpected "+key+" execution: "+observations[key])
    used = epoch.registry(work/"Cargo.lock")
    if not used or not used <= epoch.registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("fixture differs from the selected service registry lock")
    return {"observations":observations,"registry_packages":len(used)}


PINS = {
    WIRE_GAME:"0f8ba0f41f8ca2083db1c34e51cb80528a88546dacba1a3feb8236a4c60c0ce4",
    schema.BOUND:"d5e94695b59d8f2ac7cf8b2ed858f63c56a5de39b7d0b5ea2731a3746aeb948e",
    DRIVER:"06d8282e991937227a5c2dd2205b0f7640b7c95ec0cf95c1efbdb6f7fd5dafae",
    BOUNDARY:"99755cd2bb9680b24c4192022c5e8bbfd9c4c9f255a814c70af9741a539afee0",
}
LAW = HERE/"wire_origin_law.rs"
CONTROLS = {
    "accept_length_only": (SOURCE,"if same(v.as_slice(),ct)", "if v.len()==ct.len()"),
    "ignore_request_owner": (SOURCE,"if r.at.context==ctx && r.at.session==id {","if r.at.context==ctx {"),
    "roll_back_refused_cursor": (SOURCE,"matches!(out,Answer::Ready(_)|Answer::Refused)", "matches!(out,Answer::Ready(_))"),
    "answer_other_client": (SOURCE,"if !authorized(self.tokens.as_slice(),id,a)", "if false"),
    "suppress_allowed_response": (SOURCE,"if !authorized(self.tokens.as_slice(),id,a)", "if true"),
    "ignore_first_collision": (LAW,"cost(law,Event::OriginFailure)+cost(law,Event::RepeatedFirst),",
                               "cost(law,Event::OriginFailure),"),
}


INPUT_CONTROLS = {
    "reuse_initial_cursor": ("Cursor::NextResponder(*id as u128+1)","Cursor::Genesis"),
    "swap_flight_components": ("Fields::Peer(&f[..32],&f[32..])","Fields::Peer(&f[32..],&f[..32])"),
    "change_message_nonce": ("Fields::Send(m.as_slice(),*b,0)","Fields::Send(m.as_slice(),*b,1)"),
    "address_the_first_replica": ("address:at.address()","address:Address::Root"),
    "omit_responder_count": ("seq![k,k,e,e,k,e,k,","seq![k,k,0nat,e,k,e,k,"),
}


OUTPUT_CONTROLS = {
    "skip_challenge_echo":(OUTPUTS,"!matches_frame(&echo,ch) || ",""),
    "ignore_reply_cursor":(OUTPUTS,"if i==j=>context(ch,out)","=>context(ch,out)"),
    "omit_packet_tag_comparison":(OUTPUTS,"if matches_frame(&p.frame,&f)","if p.frame.len()==52"),
    "accept_counter_one":(OUTPUTS,"if n!=0 || ct.len()<16","if n>1 || ct.len()<16"),
    "treat_unexpected_reply_as_silence":(OUTPUTS,"_=>Answer::Fault,\n    };","_=>Answer::Quiet,\n    };"),
    "reverse_external_keys":(OUTPUTS,"second:f,receive,send}","second:f,receive:send,send:receive}"),
    "grant_after_failed_flush":(OUTPUTS,"if ok && matches!(self.writer.status()","if matches!(self.writer.status()"),
    "publish_external_packet_twice":(PUBLIC,"Answer::First(f)|Answer::Protected(f)=>&f[..]",
                                     "Answer::First(f)|Answer::Protected(f)|Answer::External(f)=>&f[..]"),
}


def controls(work,flags,entry,changes):
    answers = {}
    for name,(source,before,after) in changes.items():
        target = work/source.name
        original = source.read_text()
        try:
            target.write_text(once(original,before,after))
            status,log = base.checked([*flags,work/entry.name],work)
        finally:
            target.write_text(original)
        verdict = re.search(r"^error: (postcondition not satisfied|assertion failed|invariant not satisfied at end of loop body)",log,re.M)
        if (not status or not verdict or not re.search(rf"{re.escape(source.name)}:\d+:\d+",log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|rlimit|resource limit|timed? ?out|internal error",log,re.I)):
            raise ValueError(f"missing verification rejection for {name}\n{log[-1800:]}")
        answers[name] = verdict[1]
    return answers


def replay(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    driver, boundary = (json.loads(p.read_bytes()) for p in (DRIVER,BOUNDARY))
    if (any(base.sha(p)!=pin for p,pin in PINS.items())
            or any(base.sha(ROOT/p)!=v for p,v in (driver["inputs_sha256"]|boundary["source_sha256"]).items())
            or any(source_tree(ROOT/p)!=v for p,v in boundary["source_trees_sha256"].items())
            or boundary["tools_sha256"]!=driver["tools_sha256"] or base.sha(rustc)!=boundary["rustc_sha256"]
            or any(base.sha(verus.parent/p)!=v for p,v in boundary["tools_sha256"].items())):
        raise ValueError("different scheduler, issued boundary or selected proof tools")
    game = generate()
    origins = json.loads(WIRE_GAME.read_bytes())
    if (schema.resources.sha(game.encode())!=origins["issued_game_sha256"]
            or any(base.sha(ROOT/p)!=v for p,v in origins["source_sha256"].items())
            or any(base.sha(ROOT/p)!=v for p,v in json.loads(schema.BOUND.read_bytes())["source_sha256"].items())):
        raise ValueError("different issued computational game or expression inputs")
    interleaved.stage(work)
    scheduler = work/"query_driver.rs"
    if base.sha(scheduler)!=driver["staged_driver_sha256"]:
        raise ValueError("different executable scheduler")
    interface = schema.check(game,scheduler.read_text(),INPUTS.read_text())
    returns = schema.replies(game)
    with scheduler.open("a") as f:
        f.write(SUPPLEMENT.read_text())
    for path in (SOURCE,LAW,INPUTS,OUTPUTS,PUBLIC):
        (work/path.name).write_bytes(path.read_bytes())
    flags = [verus,"--no-cheating","--triggers-mode","silent","--rlimit","60","--num-threads","3",
             "--crate-type","lib","--out-dir",work,"-L",f"dependency={work}"]
    counts = {}
    counts["scheduler"] = base.strict([*flags,"--compile","--export",work/"query_driver.vir",
                                      "--crate-name","query_driver",scheduler],work)
    scheduler_flags = [*flags,"--import",f"query_driver={work}/query_driver.vir",
               "--extern",f"query_driver={work}/libquery_driver.rlib"]
    article = [*scheduler_flags,"--crate-name","wire_origin"]
    counts["relay_and_law"] = base.strict([*article,"--compile","--export",work/"wire_origin.vir",work/SOURCE.name],work)
    lower = [*scheduler_flags,"--import",f"wire_origin={work}/wire_origin.vir",
             "--extern",f"wire_origin={work}/libwire_origin.rlib","--crate-name","issued_inputs"]
    counts["issued_inputs"] = base.strict([*lower,"--compile","--export",work/"issued_inputs.vir",work/INPUTS.name],work)
    output_flags = [*lower[:-2],"--import",f"issued_inputs={work}/issued_inputs.vir",
                    "--extern",f"issued_inputs={work}/libissued_inputs.rlib"]
    for name,source in [("confined_boundary",base.BOUNDARY/"lib.rs"),("application_frame",FRAME)]:
        vir = work/(name+".vir")
        counts[name] = base.strict([*flags,"--compile","--export",vir,"--crate-name",name,source],work)
        output_flags += ["--import",f"{name}={vir}","--extern",f"{name}={work}/lib{name}.rlib"]
    output_flags += ["--crate-name","issued_outputs"]
    counts["issued_outputs"] = base.strict([*output_flags,"--compile",work/OUTPUTS.name],work)
    runtime = work/"native"
    runtime.mkdir()
    executed = vectors(runtime,scheduler)
    rejected = controls(work,article,SOURCE,CONTROLS)
    rejected.update(controls(work,lower,INPUTS,{key:(INPUTS,*change) for key,change in INPUT_CONTROLS.items()}))
    rejected.update(controls(work,output_flags,OUTPUTS,OUTPUT_CONTROLS))
    paths = [SOURCE,LAW,SUPPLEMENT,FIXTURE,INPUTS,HERE/"issued_inputs_vectors.rs",OUTPUTS,PUBLIC,FRAME,
             HERE/"issued_outputs_vectors.rs",ROOT/"tee/boundary/src/offer.rs",ROOT/"tee/boundary/src/effects.rs",
             Path(__file__),Path(schema.__file__),Path(schema.resources.__file__),*PINS,ROOT/"tee/Cargo.lock",ROOT/"tee/boundary/Cargo.toml",
             HERE/"wire_origin_game.py",HERE/"check_wire_origin_game.py",Path(epoch.__file__)]
    return {"strict_verified":counts,"controls":rejected,"native_execution":executed,"issued_input_schema":interface,"issued_output_schema":returns,
            "staged_scheduler_sha256":base.sha(scheduler),"staged_boundary_sha256":boundary["staged_boundary_sha256"],
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in paths},
            "tools_sha256":boundary["tools_sha256"],"rustc_sha256":base.sha(rustc)}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
