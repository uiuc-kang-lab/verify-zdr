#!/usr/bin/env python3
"""Join the selected first-flight syscall/reader cut and the original closed Snow verdict on both services."""
import argparse
import gzip
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import shutil
import struct
import tempfile

from check_first_flight_responder import HERE, IMAGES, ROOT, bind as dispatch_bind, file_offset, sha
import check_finished_channel as finished
import check_handshake_roundtrip_vectors as vectors
from first_flight_verdict import reader
from first_flight_verdict_worker import caller
from kv_lifetime_machine import decoded, require

STATIC = ROOT / "experiments/static-sha256"
HANDOFF = HERE / "first_flight_responder-evidence.json"
PRIOR = STATIC / "noise-transcript-evidence.json"
LOG = HERE / "first_flight_verdict_kernel.log.gz"
COLD = HERE / "first_flight_verdict_kernel_receipt.json.gz"
TERMS = ("CANDIDATE_SNOW_DECRYPT_ABI_MATCH","CANDIDATE_NOISE_READER_TAG_DECISION",
         "SNOW_HANDSHAKE_TAG_RFC8439","CANDIDATE_NOISE_READER_COMMIT_TRANSCRIPT","CANDIDATE_NOISE_READER_AUTH_RETIRE")
READ = lambda path: json.loads(path.read_bytes())
CANON = lambda obj: json.dumps(obj,sort_keys=True,separators=(",",":")).encode()


def exports():
    require(sha(PRIOR.read_bytes()) == "35e1027157bbeedf9561f74990897b30980df71779ff3552362ccae3dc25e468","changed kernel qualification")
    prior = READ(PRIOR)
    log, raw = (gzip.decompress(p.read_bytes()) for p in (LOG,COLD))
    require(sha(log) == prior["kernel_log_sha256"] and sha(raw) == prior["receipt_sha256"],"different raw kernel log or cold receipt")
    cold = json.loads(raw)
    require(cold["passed"] is True and cold["elf_sha256"] == prior["candidate_elf_sha256"] == IMAGES[0]
            and cold["logs"]["kernel.log"] == sha(log), "incorrect reference service or kernel")
    statements = finished.integration.native.validate_log(log.decode(), list(cold["theorems"]))
    require(statements == cold["theorems"]
            and {k:sha(v.encode()) for k,v in statements.items()} == prior["all_statements_sha256"],
            "cold statements differ")
    for k in TERMS:
        require(k not in cold["conditional_machine_theorems"] and statements[k].count("ensures arm") ==
                (0 if k == "SNOW_HANDSHAKE_TAG_RFC8439" else 1), "undischarged machine premise")
    return prior,cold,{k:sha(statements[k].encode()) for k in TERMS}


def bind_inputs(elf, work, image_hash, prior, cold):
    _, code = finished.bind(elf,work)
    data = elf.read_bytes()
    images = {n+".bin":sha((work / (n+".bin")).read_bytes()) for n in set(cold["layout"]) | {"result_shifts"}}
    digest = sha(CANON(images))
    require(len(images) == 45 and digest == prior["prepared_proof_inputs"]["machine_image_map_sha256"],
            "different compiler proof inputs for this ELF")
    constants = {}
    for n,item in cold["linked_constants"].items():
        address = int(item["address"],16)
        blob = finished.integration.native.elf._linked_data(data,address,item["bytes"],6 if item["relro"] else 4,relro=item["relro"])
        require(sha(blob) == item["sha256"], "changed kernel literal or dispatch " + n)
        constants[n] = sha(blob)
        if n == "chacha_constant":
            require(int.from_bytes(blob,"little") == 142395606799862307709414285570774956133,"wrong sigma")
        if n == "zero_key":
            require(blob == bytes(32),"wrong retired key")
    linked = work / "input"
    linked.mkdir()
    h,_,caller_code,_ = dispatch_bind(elf,linked)
    require(h == image_hash, "different input worker ELF")
    return code | caller_code,{"snapshots":len(images),"snapshots_sha256":digest,"constants":constants}


def controls(image,code,pre):
    result = {}
    for label,pc,old,new,match,reason in (
        ("wrong retirement source",0xB069B0,0x9134E021,0x91350021,False,"retire installed receive key argument 1"),
        ("reversed tag decision",0xB069C0,0x34000928,0x35000928,False,"native branch disagrees"),
        ("reject publishes a peer",0xB069C4,0x3900027F,0x39000273,False,"published reader option"),
        ("changed accepted tag input",0xB06AFC,0x910082A3,0x910002A3,True,"commit exactly the received tag argument 3"),
    ):
        off = file_offset(image,pc)
        require(struct.unpack_from("<I",image,off)[0] == old,"different reader control source")
        data = bytearray(image)
        struct.pack_into("<I",data,off,new)
        try:
            reader(bytes(data),match,pre)
        except ValueError as exc:
            require(reason in str(exc),"unrelated reader mutation failure: "+str(exc))
        else:
            raise ValueError("undetected " + label)
        result[label] = {"pc":hex(pc),"refused":reason}
    for label,pc,old,new,outcome,reason in (
        ("mismatch requests randomness",0xB08ABC,0x34002EC8,0x35002EC8,"tag_mismatch","fresh response randomness"),
        ("writer substitutes its own key",0xB08AF8,0x911303E3,0x911383E3,"send","writer uses generated secret and actual peer"),
        ("truncated response",0xB05C60,0x52800602,0x528005E2,"send","original socket, reply bytes"),
    ):
        require(int.from_bytes(code[pc].bytes,"little") == old,"different worker control source")
        mutated = code | decoded(new.to_bytes(4,"little"),pc)
        try:
            caller(mutated,outcome)
        except ValueError as exc:
            require(reason in str(exc),"unrelated worker mutation failure: "+str(exc))
        else:
            raise ValueError("undetected "+label)
        result[label] = {"pc":hex(pc),"refused":reason}
    try:
        reader(image,True,pre,offset_delta=16)
    except ValueError as exc:
        require("Snow stack" in str(exc),"unexpected layout control: "+str(exc))
    else:
        raise ValueError("accepted shifted theorem instantiation")
    result["shifted Snow stack"] = {"offset_delta":16,"refused":"Snow stack"}
    return result


def run(profile, elf, clang, lld, qemu):
    prior,cold,statements = exports()
    elf = Path(elf)
    data = elf.read_bytes()
    h = sha(data)
    require(h == IMAGES[("original","framed").index(profile)] and sha(HANDOFF.read_bytes()) ==
            "2065faa4316873920a9b6b9bc89000b634f550e48ac067ab6b4f9e4e7deac1d5","wrong service or input proof")
    lower = READ(HANDOFF)
    require(all(sha((ROOT/p).read_bytes()) == v for p,v in lower["source_inputs_sha256"].items()),
            "changed source or receipt for received bytes")
    old = lower["images"][profile]
    require(old["elf_sha256"] == h and old["receiver"]["decrypt_entry"] == "0xb41eac","different receiving service")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        code, bound = bind_inputs(elf,work,h,prior,cold)
        runtime = work / "vectors"
        runtime.mkdir()
        symbols = READ(finished.integration.LAYOUT)
        runner = vectors.build_linked_runner(elf,runtime,clang,lld,
                {k:symbols[k] for k in ("write_handshake","read_handshake")},
                (STATIC / "handshake_roundtrip_vectors.S").read_text(),h)
        observed = dict(vectors.run_pairs(runner,qemu))
    pre = old["reader_cuts"]["nonzero"]
    counts = {k:reader(data,valid,pre) for k,valid in (("match",True),("mismatch",False))}
    counts["match"].update(peer_bytes=32, state="first expand and SHA256(mixed transcript || received tag)",
                           retired_bytes=32, option=1)
    counts["mismatch"].update(peer_bytes=0, state="unchanged", retired_bytes=32, option=0)
    allowed = {}
    for owned in (False,True):
        for outcome in ("tag_mismatch","rng_error","writer_error","send"):
            allowed[outcome+"_"+("owned" if owned else "empty")] = caller(code,outcome,owned)
    return {"elf_sha256":h, "input_report_sha256":sha(CANON(old)), "source_kernel_elf_sha256":cold["elf_sha256"],
            "kernel_log_sha256":prior["kernel_log_sha256"],"cold_receipt_sha256":prior["receipt_sha256"],
            "statements_sha256":statements,"bound":bound,"qemu":observed,"reader":counts,"worker":allowed,
            "controls":controls(data,code,pre),"physical_layout":{"snow_base":-4544,"snow_frame_bytes":1056,
            "reader_frame_bytes":656,"key_retired_bytes":32,"saved_x19_through_x29":True,
            "reader_return":"0xb08ab8","worker_failure":"0xb13848","response_frame":"0xb06554"}}


def receipt(original, framed, clang, lld, qemu):
    images = {p:run(p,elf,clang,lld,qemu) for p,elf in (("original",original),("framed",framed))}
    inputs = [Path(__file__), HERE / "first_flight_verdict.py",HERE / "first_flight_verdict_worker.py",HANDOFF,PRIOR,LOG,COLD,
              STATIC / "check_handshake_roundtrip_vectors.py",STATIC / "check_reader_shared_vectors.py",
              STATIC / "handshake_roundtrip_vectors.S", STATIC / "noise_reader_cipher_auth.ml",STATIC / "snow_decrypt_return.ml",
              STATIC / "snow_decrypt_caller_abi.ml"]
    return {"images":images,"handoff_sha256":sha(HANDOFF.read_bytes()),"triton":version("triton-library"),
            "tools_sha256":{key:sha(Path(shutil.which(path)).read_bytes()) for key,path in (("clang",clang),("lld",lld),("qemu",qemu))},
            "source_inputs_sha256":{p.relative_to(ROOT).as_posix():sha(p.read_bytes()) for p in inputs},
            "scope":{"equality":"snow_handshake_tag k (word 0) lo hi = received_tag",
                     "match":"reader returns the original 32-byte peer and commits updated chain/transcript",
                     "mismatch":"reader returns None with unchanged state; worker reports error 4 before generating a response",
                     "sending":"accepted tag, successful randomness and response writer, responder Split and ordinary drops",
                     "premises":"same successful offer, incoming bounded stream, stage-4 owner, valid full working stack and separated cipher object, ordinary hash/DH/HMAC and callee returns"}}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original",type=Path)
    parser.add_argument("framed",type=Path)
    for key,default in (("clang","clang"),("lld","ld.lld"),("qemu","qemu-aarch64")):
        parser.add_argument("--"+key,default=default)
    args=parser.parse_args()
    print(json.dumps(receipt(**vars(args)),indent=2,sort_keys=True))
