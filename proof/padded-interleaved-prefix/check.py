"""Recheck the clipped numerical schedule alongside the original socket transfer."""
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
PROOF=HERE.parent
ROOT=PROOF.parent


def load(n):
    spec=importlib.util.spec_from_file_location(n,PROOF/n/"check.py")
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def stage_socket(exports,work):
    parent=load("padded-socket-request-stop")
    lib,_,pins=parent.prior.stage(exports,work)
    parent.install(lib)
    tool=Path(os.environ["ZDR_VERUS"])
    args=[tool,"--no-cheating","--num-threads","1","--rlimit","50","--triggers-mode","silent","--crate-type","rlib",
          "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",f"confined_boundary={exports}/libconfined_boundary.rlib",
          "--crate-name","socket_source","--compile","--export",work/"socket_source.vir",lib]
    good=subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=300)
    count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    return int(count[1]),pins


def check(exports,work):
    sock=work/"sockets";sock.mkdir()
    socket_count,socket_inputs=stage_socket(exports,sock)
    verifier=load("padded-two-starts")
    verify,deps,base,inputs,sha=verifier.stage(exports,work)
    for name in ("padded-socket-request-stop","padded-interleaved-starts"):
        receipt=PROOF/name/"evidence.json"
        for f,h in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT/f)!=h:raise ValueError(f)
        inputs.append(receipt)
    native=PROOF/"padded-interleaved-starts/native-evidence.json"
    fixture=json.loads(native.read_bytes())
    for f,h in fixture["inputs_sha256"].items():
        if sha(ROOT/f)!=h:raise ValueError(f)
    if fixture["rows"]!=["A_request=16425 B_read=11 A_response=0 A_release=false",
                         "A_request=16425 B_read=16425 A_response=61474 A_release=true"]:
        raise ValueError("native schedule changed")
    src=work/"src"
    modules=[PROOF/"padded-interleaved-starts/interleave.rs",HERE/"prefix.rs"]
    with (src/"lib.rs").open("a") as out:
        for path in modules:
            shutil.copyfile(path,src/path.name)
            out.write(f"\npub mod {path.stem};\n")
    extra=["--import",f"socket_source={sock}/socket_source.vir","--extern",f"socket_source={sock}/libsocket_source.rlib",
           "-L",f"dependency={exports}"]
    socket_module=HERE/"socket.rs"
    bridge=work/"bridge";bridge.mkdir()
    shutil.copyfile(socket_module,bridge/"socket.rs")
    (bridge/"lib.rs").write_text("pub use numerical::{duplex,interleave,noise,prefix,read,stopped,two}; pub mod socket;\n")
    paths=[*inputs,*socket_inputs,*modules,socket_module,HERE/"check.py",native]
    hashes={str(f.relative_to(ROOT)):sha(f) for f in paths}
    count=verify([*deps,"--crate-name","numerical","--export","numerical.vir","--compile","src/lib.rs"])
    numerical=["--extern",f"numerical={work}/libnumerical.rlib","--import",f"numerical={work}/numerical.vir",
               "-L",f"dependency={work}"]
    bridged=verify([*deps,*extra,*numerical,"--crate-name","bridge","--compile","bridge/lib.rs"])
    controls=[
        ("leak_B_response","prefix","hidden_suffix","Some((req,_))=>Some(received","Some((_,req))=>Some(received"),
        ("ignore_public_cut","prefix","native_read","Some(w)=>Some(bytes(g,w))","Some(w)=>Some(w)"),
        ("run_B_handler_after_short_read","prefix","hidden_suffix","if stock(got){next(got)}else{None}","next(got)"),
        ("supply_12_bytes_to_11_byte_observer","prefix","native_read","if short{11int}else{16425int}","if short{12int}else{16425int}"),
        ("report_release_on_short_B_read","socket","transfer","p::native_gate(x,y)==!short","p::native_gate(x,y)==short"),
    ]
    flags=[os.environ["ZDR_VERUS"],"--crate-type","lib","--num-threads","1","--rlimit","12","--triggers-mode","silent",*deps]
    for label,mod,method,before,after in controls:
        path=(bridge if mod=="socket" else src)/(mod+".rs");source=path.read_text()
        imported=[*extra,*numerical] if mod=="socket" else []
        entry="bridge/lib.rs" if mod=="socket" else "src/lib.rs"
        if source.count(before)!=1:raise ValueError(label)
        path.write_text(source.replace(before,after))
        trial=subprocess.run([*flags,*imported,"--verify-only-module",mod,"--verify-function",method,entry],cwd=work,text=True,capture_output=True,timeout=120)
        path.write_text(source)
        if trial.returncode!=1 or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)",trial.stderr):
            raise ValueError(label+trial.stdout+trial.stderr)
    if any(sha(ROOT/n)!=h for n,h in hashes.items()):raise ValueError("input changed")
    return dict(verified=dict(sockets=socket_count,primitive_base=base,numerical=count,bridge=bridged),
                inputs_sha256=hashes,rejected_changes=[r[0] for r in controls])


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
