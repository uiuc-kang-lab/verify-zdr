"""Stage the enrolled handshake and V3 packet games under the same boundary export."""
import importlib.util
from pathlib import Path
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent


def load(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def stage(exports, work):
    packet=load("v3_packet_stage",PROOF/"v3-relay-packet-privacy/check.py")
    deps=packet.stage(work,exports)
    src=work/"src"
    mix=load("mix_stage",PROOF/"padded-second-mix/check.py")
    mix.install(src/"lib.rs")
    shutil.copy(PROOF/"padded-handshake-traffic/continuation.rs",src)
    with (src/"lib.rs").open("a") as lib:
        lib.write("pub mod continuation;\n")
    sys.path.insert(0,str(PROOF/"packet-hkdf-prf"))
    kdf=load("kdf_stage",PROOF/"packet-hkdf-prf/check.py")
    scratch=work/"kdf"
    scratch.mkdir()
    kdf.stage(PROOF.parent,scratch,kdf.a.verify_inputs(PROOF.parent))
    odh=load("odh_stage",PROOF/"padded-odh-traffic/check.py")
    odh.install(src,scratch/"signed_expression.rs")
    for name,directory in [("read","padded-adaptive-read"),("stopped","padded-stopped-handshake-game"),
                           ("sampled","padded-sampled-handshake")]:
        shutil.copy(PROOF/directory/(name+".rs"),src)
        with (src/"lib.rs").open("a") as lib:
            lib.write(f"pub mod {name};\n")
    for name in ["key_law","shared_issuer","attested_source","application_keys","raw_draws","source_mass","key_projection","physical_arm","count_wire","allocations","eligible"]:
        shutil.copy(HERE/(name+".rs"),src)
        with (src/"lib.rs").open("a") as lib:
            lib.write(f"pub mod {name};\n")
    shutil.copy(PROOF/"padded-exponent-sampling/tickets.rs",src/"exponent_tickets.rs")
    with (src/"lib.rs").open("a") as lib:
        lib.write('#[path="exponent_tickets.rs"] pub mod tickets;\n')
    shutil.copy(HERE/"tickets.rs",src)
    return packet,deps


def check(exports,work):
    packet,deps=stage(exports,work)
    args = [*deps,"src/lib.rs"]
    print(packet.verify(work,args),flush=True)
    for module,before,after in [
        ("eligible", "if keep(i){z(i)}else{a::zero()}", "z(i)"),
        ("key_projection", "b::unpack(p,r).3", "b::unpack(p,r).1"),
        ("allocations", "z(h)(i,j)>0 ==> view(i,j)==rows[h as int].0", "z(h)(i,j)>0 ==> true"),
        ("count_wire", "+m*n*d*k*(nested::price(g,o,true)+nested::price(g,o,false))",
         "+m*n*d*k*nested::price(g,o,true)"),
        ("raw_draws", "let u=f::rank(x.responder_static)*w+f::rank(x.initiator);",
         "let u=f::rank(x.initiator)*w+f::rank(x.responder_static);"),
        ("source_mass", "<=d*((m-c) as nat)+q*j::fee", "<=q*j::fee"),
        ("key_law", "output::<P,S>(g,x,n,a,(ck,b))", "output::<P,S>(g,x,n,a,(b,b))"),
        ("shared_issuer", "start(p,out.signer,(p.inner)", "start(p,p.state,(p.inner)"),
        ("shared_issuer", "+bank::sum(a,|i:nat|inner_price::<P,S,Q>(a,b,p,v,i))", ""),
    ]:
        path = work/"src"/(module+".rs")
        source = path.read_text()
        if source.count(before)!=1:
            raise ValueError(before)
        path.write_text(source.replace(before,after))
        packet.verify(work,args,reject=True)
        path.write_text(source)
        print(f"rejected {module}: {before}",flush=True)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(),Path(directory))
