"""Run the staged client request and service model routes and check their on-wire transcript."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ARM=HERE.parent/"padded-arm64"
spec=importlib.util.spec_from_file_location("padded_arm",ARM/"build.py")
arm=importlib.util.module_from_spec(spec)
spec.loader.exec_module(arm)
replay=arm.replay
sha=replay.fixture.sha

def build(work):
    tee=replay.stage(work)
    path=tee/"nitro/src/protocol.rs"
    text=path.read_text()
    for method,fragment in [("request(","request.in"),("serve_model<","service.in")]:
        text=arm.install_body(text,method,(ARM/fragment).read_text())
    path.write_text(text)
    examples=tee/"nitro/examples"
    examples.mkdir(exist_ok=True)
    common=(replay.FIX/"peer.rs").read_text().split("fn main(){")[0]
    (examples/"routed_peer.rs").write_text(common+(HERE/"peer.rs").read_text())
    result=subprocess.check_output(["cargo","build","--release","--locked","--offline","--manifest-path",tee/"Cargo.toml",
        "-p","confined-nitro","--example","routed_peer","--no-default-features","--features","snow/use-getrandom,service",
        "--message-format=json-render-diagnostics"],cwd=work,text=True,env={**os.environ,"CARGO_BUILD_JOBS":"1"})
    exe,=[r["executable"] for line in result.splitlines() if (r:=json.loads(line)).get("executable")]
    return path,exe

def forward(source,destination):
    data=bytearray()
    try:
        while chunk:=source.recv(65536):
            data.extend(chunk)
            destination.sendall(chunk)
    finally:
        try:
            destination.shutdown(socket.SHUT_WR)
        except OSError:
            pass
    return bytes(data)

def frames(stream):
    result=[]
    while stream:
        if len(stream)<4: raise ValueError("truncated header")
        n=int.from_bytes(stream[:4],"big")
        if not 0<n<=len(stream)-4: raise ValueError("invalid framed length")
        result.append(stream[4:4+n])
        stream=stream[4+n:]
    return result

def run(exe,env):
    local,from_client=socket.socketpair()
    remote,from_server=socket.socketpair()
    with local,remote,from_client,from_server,ThreadPoolExecutor(2) as relay:
        for peer in (from_client,from_server): peer.settimeout(610)
        with subprocess.Popen([exe,"server"],stdin=remote,stdout=subprocess.PIPE,env=env,text=True) as server:
            remote.close()
            with subprocess.Popen([exe,"client"],stdin=local,stdout=subprocess.PIPE,env=env,text=True) as client:
                local.close()
                incoming=relay.submit(forward,from_client,from_server)
                outgoing=relay.submit(forward,from_server,from_client)
                answer=client.communicate(timeout=620)[0].strip()
                ack=server.communicate(timeout=620)[0].strip()
                if client.returncode or server.returncode: raise ValueError((client.returncode,server.returncode))
                return answer,ack,frames(incoming.result()),frames(outgoing.result())

def verify(work,arm_reference):
    reference=json.loads((ROOT/"tee/nitro/local-validation.json").read_bytes())
    prior=replay.source_pins(ROOT/"tee/nitro/local-validation.json")
    path,exe=build(work)
    # Accept either the live ARM build's staged file or its completed build receipt.
    arm_sha=json.loads(arm_reference.read_bytes())["staged_protocol_sha256"] if arm_reference.suffix==".json" else sha(arm_reference)
    if sha(path)!=arm_sha: raise ValueError("different ARM/native staged protocols")
    replay.fixture.credentials(work)
    weights=Path(os.environ.get("ZDR_WEIGHTS",ROOT/"target/original-first-release/unsigned-inputs/image/model.bf16")).resolve()
    model_sha=reference["real_model_encrypted_session"]["model_sha256"]
    tokenizer_sha=reference["tokenizer_sha256"]
    env={**os.environ,"ZDR_WEIGHTS":str(weights),"MODEL_SHA256":model_sha,"TOKENIZER_SHA256":tokenizer_sha,
         "ISSUER":str(replay.FIX/"issuer.py"),"VERIFY_ADAPTER":str(replay.fixture.AUTH/"issuer_offer_origin_fixture.py"),
         "FIXTURE_ROOT":str(work/"root"),"FIXTURE_LEAF":str(work/"leaf")}
    answer,ack,client,server=run(exe,env)
    if answer!=reference["real_model_encrypted_session"]["expected_response"]:
        raise ValueError("different Qwen response")
    nonce,first,request,receipt=client
    offer,second,response=server
    fields=offer[36:164]
    cfg=json.loads((ROOT/"proof/padded-profile-binding/evidence.json").read_bytes())["configuration_sha256"]["padded"]
    expected=bytes([1])*32+bytes.fromhex(model_sha+tokenizer_sha+cfg)
    if (len(nonce),len(first),len(request),len(receipt),len(second),len(response))!=(32,48,16421,32,48,61470):
        raise ValueError("unexpected on-wire frame width")
    if offer[:4]!=b"ZTO1" or fields!=expected or offer[164:172]!=bytes.fromhex("000040080000f000"):
        raise ValueError("issued identities or limits")
    binding=hashlib.sha256(b"confined-tee/attested-channel/v1\0Noise_NK_25519_ChaChaPoly_SHA256"+nonce+offer[4:36]+
                           hashlib.sha256(b"zdr-tee/deployment-identity/v1\0"+fields).digest()).hexdigest()
    if ack!="confirmed "+binding or receipt!=hashlib.sha256(response).digest():
        raise ValueError("different live signed binding or receipt")
    if replay.source_pins(ROOT/"tee/nitro/local-validation.json")!=prior: raise ValueError("changed endpoint source")
    files=[HERE/"check.py",HERE/"peer.rs",ARM/"request.in",ARM/"service.in",ARM/"build.py",
           replay.HERE/"check.py",replay.HERE/"evidence.json",ROOT/"tee/nitro/src/protocol.rs",ROOT/"tee/Cargo.lock"]
    return {"target":subprocess.check_output(["rustc","-vV"],text=True).split("host: ")[1].splitlines()[0],
            "arm_staged_protocol_sha256":arm_sha,"native_staged_protocol_sha256":sha(path),"model_sha256":model_sha,
            "tokenizer_sha256":tokenizer_sha,"returned_text":answer,"complete_frame_bytes":{"request":len(request)+4,
            "response":len(response)+4,"receipt":len(receipt)+4},"server_confirmed":True,
            "receipt_matched_complete_response_ciphertext":True,"live_report_binding_matched":True,
            "source_sha256":{str(f.relative_to(ROOT)):sha(f) for f in files}}

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("arm_reference",type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),parser.parse_args().arm_reference.resolve()),sort_keys=True,indent=2))
