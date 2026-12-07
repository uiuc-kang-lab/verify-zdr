"""Exercise both profile combinations in each direction using isolated, locked peer builds."""
import hashlib
import json
import os
import inspect
from contextlib import nullcontext
from unittest.mock import patch
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROFILE=ROOT/"proof/padded-profile-binding"
AUTH=ROOT/"proof/ideal-attestation"
sys.path[:0]=[str(PROFILE),str(AUTH)]
from stage import stage_preimage
import issuer_offer_origin_fixture as authority

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def build(work):
    for name in ["Cargo.toml","src","examples",".tools"]:
        (work/name).symlink_to(ROOT/name)
    tee=work/"tee"
    shutil.copytree(ROOT/"tee",tee,ignore=shutil.ignore_patterns("target",".git","release"))
    example=tee/"nitro/examples/profile_peer.rs"
    example.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE/"peer.rs",example)
    preimage=tee/"boundary/src/preimage.rs"
    source=preimage.read_text()
    result={}
    for name,text in [("legacy",source),("padded",stage_preimage(source))]:
        preimage.write_text(text)
        output=subprocess.check_output(["cargo","build","--release","--offline","--locked","--manifest-path",tee/"Cargo.toml",
                "-p","confined-nitro","--example","profile_peer","--no-default-features","--features","snow/use-getrandom",
                "--message-format=json-render-diagnostics"],cwd=work,text=True,env={**os.environ,"CARGO_BUILD_JOBS":"1"})
        artifact,=[r["executable"] for line in output.splitlines() if (r:=json.loads(line)).get("executable")]
        result[name]=work/name
        shutil.copyfile(artifact,result[name]); result[name].chmod(0o700)
    return result

def credentials(work):
    # cryptography 43 supports the fixture CA but does not expose the newer
    # deterministic signature option on CertificateBuilder. Issue the exact
    # same test certificate template once and share the DERs between peers.
    builder=authority.x509.CertificateBuilder
    sign=builder.sign
    compat=nullcontext()
    if "ecdsa_deterministic" not in inspect.signature(sign).parameters:
        def compatible(self,key,algorithm,*,ecdsa_deterministic):
            return sign(self,key,algorithm)
        compat=patch.object(builder,"sign",compatible)
    ec=authority.ec
    rootkey=ec.derive_private_key(101,ec.SECP384R1())
    with compat:
        root=authority.certificate(rootkey,"FV test root",None,rootkey,True)
        leaf=authority.certificate(ec.derive_private_key(203,ec.SECP384R1()),"FV test issuer",root.subject,rootkey,False)
    for name,cert in [("root",root),("leaf",leaf)]:
        (work/name).write_bytes(cert.public_bytes(authority.serialization.Encoding.DER))

def check():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        peers=build(work)
        credentials(work)
        env={**os.environ,"ISSUER":str(HERE/"issuer.py"),"VERIFY_ADAPTER":str(AUTH/"issuer_offer_origin_fixture.py"),
             "FIXTURE_ROOT":str(work/"root"),"FIXTURE_LEAF":str(work/"leaf")}
        rows=[]
        for client in peers:
            for server in peers:
                outcome="match" if client==server else "mismatch"
                a,b=socket.socketpair()
                with a,b,subprocess.Popen([peers[server],"server",outcome],stdin=b,stdout=subprocess.PIPE,env=env,text=True) as srv:
                    b.close()
                    with subprocess.Popen([peers[client],"client",outcome],stdin=a,stdout=subprocess.PIPE,env=env,text=True) as cli:
                        a.close()
                        c=cli.communicate(timeout=30)[0].strip()
                        s=srv.communicate(timeout=30)[0].strip()
                        if cli.returncode or srv.returncode:
                            raise ValueError(f"{client}/{server}: {c!r}, {s!r}")
                rows.append({"client":client,"server":server,"client_observed":c,"server_observed":s})
        profiles={r["client"]:r["client_observed"].split("config=")[1] for r in rows}
        if len(set(profiles.values()))!=2:
            raise ValueError("identical profile commitments")
    inputs=[HERE/"check.py",HERE/"peer.rs",HERE/"issuer.py",PROFILE/"stage.py",AUTH/"issuer_offer_origin_fixture.py",
        ROOT/"tee/Cargo.lock",ROOT/"tee/nitro/src/config.rs",ROOT/"tee/nitro/src/protocol.rs",ROOT/"tee/src/channel.rs",
        *(ROOT/"tee/boundary/src"/(n+".rs") for n in ["client","server","preimage","effects","policy","offer","attestation_acceptance",
            "attestation_path","attestation_document","p384_signature","noise_nk"])]
    return {"rows":rows,"profile_digests":profiles,"source_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs}}
if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
