#!/usr/bin/env python3
"""Replay the replicated real/length-dummy traffic game and executable packet sender."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

import check_executable_observer as base
from prepare_dummy_game import generate

HERE, ROOT = base.HERE, base.ROOT
GAME = base.hybrid.game
CODE = HERE / "length_dummy.rs"

# Each site is in the generated process, on the path to an actual public output.
INTERFACE = (
    "in(c_public_prologue, (prologue: bitstring, challenge: bitstring, offer: bitstring));",
    "out(c_context_ready, (packet_frame(challenge),packet_frame(offer)));",
    "if counter = counter_0 && Zero(plaintext_0) = Zero(plaintext_1) then",
    "let plaintext = if_fun(secret_bit_I, plaintext_0, plaintext_1) in",
    "let ciphertext = enc(plaintext, empty_bitstring, T_i_send, counter_to_nonce(counter)) in",
    "let plaintext_data_1 = if_fun(use_original, plaintext_data_0, dummy_request(Zero(plaintext_data_0))) in",
    "let plaintext_1 = if_fun(use_original, plaintext_0, dummy_response(Zero(plaintext_0))) in",
    "initiator(i_C,key_hash, prologue, S_r_pub, secret_bit) |",
    "responder(i_C,key_hash, prologue, S_r_priv, S_r_pub, secret_bit)",
    "if not(honest_session_r) then\n        out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Leak(T_r_recv, T_r_send), packet_frame(packet_join(G_to_bitstring(E_r_pub_sent), payload2_enc))))",
    "out(c_N_init_send, (counter, ciphertext_data_send, packet_frame(ciphertext_data_send)))",
    "out(c_N_resp_send, (counter, ciphertext_data_send, packet_frame(ciphertext_data_send)))",
    "let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in",
    "out(c_client_receipt, wire_receipt)",
)


def interface(source):
    for fragment in INTERFACE:
        if source.count(fragment) != 1:
            raise ValueError("unexpected public experiment: " + fragment)


def packet():
    noise = GAME.noise
    for path in (noise.LIBRARY, GAME.NOISE / "upstream/NK-PRFODH.cv"):
        if base.sha(path) != noise.LOCK["reference_hashes"][str(path.relative_to(ROOT))]:
            raise ValueError("changed pinned computational input")
    version = subprocess.check_output([noise.TOOL, "-help"], text=True).splitlines()[0]
    if not version.startswith("Cryptoverif 2.13."):
        raise ValueError("unexpected CryptoVerif")
    src = generate()
    interface(src)
    with tempfile.TemporaryDirectory() as tmp:
        GAME.OUT = Path(tmp)
        good, output = GAME.model_proof("length-dummy", src)
        queries = noise.require_complete(output, GAME.TARGETS)
        aliases = dict(re.findall(r"^RESULT (time_\d+) = (.+)$", output, re.M))
        needed = set(re.findall(r"\btime_\d+\b", queries["bit_secrecy"]))
        times = {}
        while needed:
            name = needed.pop()
            if name not in times:
                times[name] = aliases[name]
                needed.update(re.findall(r"\btime_\d+\b", times[name]))
        if not times:
            raise ValueError("empty resource accounting")
        label = "receipt-leaks-plaintext"
        old, new, missing = GAME.MODEL_CONTROLS[label]
        bad, proof = GAME.model_proof(label, GAME.replace_once(src, old, new))
        passed = noise.proven_targets(proof, GAME.TARGETS)
        failures = [l for l in proof.splitlines() if l.startswith("RESULT Could not prove ")]
        if (set(passed) != set(GAME.TARGETS) - missing or len(failures) != 1
                or any(GAME.TARGETS[k] not in failures[0] for k in missing)
                or "All queries proved." in proof or "\nError:" in proof):
            raise ValueError("plaintext receipt did not lose exactly the secrecy query")
    selected = [HERE / "prepare_dummy_game.py", HERE / "prepare_packets.py", HERE / "check.py",
                HERE / "check_receipt_hybrid.py", HERE / "check_executable_observer.py",
                GAME.NOISE / "check.py", GAME.NOISE / "prepare.py", GAME.NOISE / "prepare_contexts.py",
                GAME.NOISE / "NK-contexts.cv", GAME.NOISE / "upstream/NK-PRFODH.cv", GAME.NOISE / "tools.lock.json"]
    return {"cryptoverif": version, "game_sha256": good["model_sha256"], "queries_proved": sorted(queries),
            "bit_secrecy": queries["bit_secrecy"], "time_aliases": times,
            "input_sha256": {str(p.relative_to(ROOT)): base.sha(p) for p in selected},
            "tool_sha256": base.sha(noise.TOOL), "library_sha256": base.sha(noise.LIBRARY),
            "receipt_leaks_plaintext": {"game_sha256": bad["model_sha256"], "unproved": sorted(missing),
                                        "proved": sorted(passed)}}


def runtime(work, cargo):
    # Resolve the same Snow features as the service software tests. All
    # transitive registry package identities must occur in the service lock.
    manifest = work / "Cargo.toml"
    manifest.write_text(f"""[package]
name="dummy-game-runtime"
version="0.0.0"
edition="2021"
[lib]
name="length_dummy"
path={json.dumps(str(CODE))}
[[bin]]
name="dummy-vectors"
path={json.dumps(str(HERE / 'dummy_vectors.rs'))}
[dependencies]
confined-boundary={{path={json.dumps(str(ROOT / 'tee/boundary'))}}}
vstd={{path={json.dumps(str(ROOT / '.tools/verus-source/source/vstd'))},default-features=false}}
snow={{path={json.dumps(str(ROOT / 'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-curve25519","use-sha2","use-chacha20poly1305","use-getrandom"]}}
zeroize={{version="=1.8.2",features=["alloc"]}}
sha2="=0.10.9"
""")
    lock = ROOT / "tee/Cargo.lock"
    shutil.copyfile(lock, work / "Cargo.lock")
    _, built = base.capture([cargo, "build", "--release", "--offline", "-j1", "--bin", "dummy-vectors", "--message-format=json",
                  "--target-dir", work / "target",
                  "--manifest-path", manifest], work)
    def packages(path):
        return {(p["name"],p["version"],p["checksum"]) for p in tomllib.loads(path.read_text())["package"]
                if "checksum" in p}
    used = packages(work / "Cargo.lock")
    if not used or not used <= packages(lock):
        raise ValueError("runtime resolved packages absent from the service lock")
    artifacts = [json.loads(line) for line in built.splitlines() if line.startswith("{")]
    binary, = [a["executable"] for a in artifacts if a["reason"]=="compiler-artifact"
               and a["target"]["name"]=="dummy-vectors" and a["executable"]]
    result = json.loads(base.capture([binary],work)[1])
    if result != {"handshakes":27,"round_trips":54,"rejected_replays":54,
                  "wrong_id_rejections":21,"receipt_digests":27}:
        raise ValueError("unexpected runtime coverage: "+str(result))
    return result | {"registry_packages_matched_to_service_lock":len(used)}


MUTATIONS = {
    "generated_prefix_byte": ("from_length","12=>49,13..=15", "12=>48,13..=15"),
    "invalid_request_budget": ("envelopes","else if j==16 {1}", "else if j==16 {0}"),
    "wrong_direction": ("send","from_length(role,cipher_len-16)", "from_length(Role::Request,cipher_len-16)"),
    "ciphertext_header_length": ("send","write_word(out,0,n as u32)", "write_word(out,0,(n-1) as u32)"),
    "use_original_private_bytes": ("dummy_arm","else {dummy(r,packet::zero(m).len())}", "else {m}"),
    "erase_owned_bytes": ("dummy_arm","LengthCommand::Known(r,m)=>WireCommand::Send(r,m)",
                          "LengthCommand::Known(r,m)=>WireCommand::Send(r,dummy(r,m.len()))"),
    "ignore_abort": ("arm","if x.deployed==x.game {0nat}", "if x.deployed.wire==x.game.wire {0nat}"),
    "skip_partial_frame": ("source_prefix","PublicView{wire:all.take(cut as int),side}","PublicView{wire:all,side}"),
    "marginals_imply_joint": ("marginal_counterexample","|p:(bool,bool)| p.0==p.1)==2",
                              "|p:(bool,bool)| p.0==p.1)==0"),
}


def strengthen(text):
    # Add proved postconditions to the existing method without editing any
    # executable production code. Conditional error poison stays in its contract.
    marker = "pub fn seal_once(&mut self,plaintext:&[u8],ciphertext:&mut[u8])->(result:Result<usize,Failure>)\n        ensures "
    return GAME.replace_once(text, marker, marker + """(result is Ok)==(!old(self).send_used() && !old(self).failed() && plaintext.len()<=65519
                && old(ciphertext).len()>=plaintext.len()+16),
            result is Ok ==> result->Ok_0==plaintext.len()+16,
            result is Err ==> final(ciphertext)@==old(ciphertext)@,
            """)


def controls(work, verify):
    original = CODE.read_text()
    file = work / CODE.name
    outcomes = {}
    for name,(function,old,new) in MUTATIONS.items():
        file.write_text(GAME.replace_once(original,old,new))
        rc, log = base.capture([*verify,"--verify-root","--verify-function",function,file],work,ok=False)
        diagnostic = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
        if (not rc or not diagnostic or not re.search(r"length_dummy\.rs:\d+:\d+",log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E",log,re.I)):
            raise ValueError("missing semantic rejection for "+name+"\n"+log)
        outcomes[name]={"function":function,"diagnostic":diagnostic[1]}
    return outcomes


def source(verus,cargo):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        boundary = work / "boundary"
        shutil.copytree(ROOT / "tee/boundary/src", boundary)
        process = boundary / "noise_nk.rs"
        process.write_text(strengthen(process.read_text()))
        flags = [verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--out-dir",work]
        count = base.strict([*flags,"--no-cheating","--compile","--crate-name","confined_boundary",
                             "--export",work/"boundary.vir",boundary/"lib.rs"],work)
        verify = [*flags,"--crate-name","length_dummy","--import",f"confined_boundary={work}/boundary.vir",
                  "--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
        sender = base.strict([*verify,"--no-cheating","--compile",CODE],work)
        rejected = controls(work,verify)
        vectors = runtime(work,cargo)
    inputs = [CODE,HERE/"dummy_vectors.rs",Path(__file__).resolve(),HERE/"prepare_dummy_game.py",
              HERE/"receipt-prefix-simulator-evidence.json",ROOT/"tee/Cargo.toml",ROOT/"tee/Cargo.lock",
              ROOT/"tee/src/noise.rs",ROOT/"tee/src/memory.rs",ROOT/"tee/vendor/snow/Cargo.toml",ROOT/"tee/vendor/snow/build.rs",
              ROOT/"tee/boundary/Cargo.toml",ROOT/"scripts/bootstrap.sh",
              *sorted((ROOT/"tee/boundary/src").glob("*.rs")),*sorted((ROOT/"tee/vendor/snow/src").rglob("*.rs"))]
    return {"strict_boundary":count,"strict_sender":sender,"runtime":vectors,"semantic_controls":rejected,
            "inputs_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in inputs},
            "tools_sha256":{n:base.sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase",required=True,choices=("source","packet"))
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS",ROOT/".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--cargo",default="cargo")
    args=parser.parse_args()
    result=packet() if args.phase=="packet" else source(args.verus.resolve(),args.cargo)
    print(json.dumps(result,indent=2,sort_keys=True))
