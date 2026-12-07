#!/usr/bin/env python3
"""Mutation regressions for the actual concrete request-to-model producer.

Verify/export the exact snapshotted inference and boundary dependencies before
checking the original producer and its mutants. No substitute producer, fake
model, or reported admission flag is used. Syntax/type errors and timeouts do
not count as semantic proof rejection. The UTF-8 shim is an explicit premise.
"""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile


PRODUCER = Path(__file__).resolve().parent
ROOT = PRODUCER.parent.parent
# Both executable guards enforce the same input policy. Relaxing only the
# parser guard is behaviorally harmless because the text layer still rejects
# oversized input; mutate both guards while leaving their specifications fixed.
INPUT_BOUND_CHECKS = """let maximum=match records::inference_tokens(request,MAX_INPUT,MAX_NEW_TOKENS as u32) {
            Some(n)=>n as usize,None=>return Completion::Rejected,
        };
        let user=match tokenizer::utf8(&request[8..]) {
            Ok(s)=>s,Err(_)=>return Completion::Rejected,
        };
        let result=text::chat_bounded_checked(&mut self.decoder,None,user,&mut self.buffers,output,
            text::Limits { max_input_bytes:MAX_INPUT,max_prompt_tokens:CONTEXT,max_output_bytes:MAX_OUTPUT },"""
MUTATIONS = {
    "request-header-substituted-for-body": (
        "tokenizer::utf8(&request[8..])",
        "tokenizer::utf8(&request[..8])",
    ),
    "token-budget-substituted": (
        "generation::Options { max_new_tokens:maximum },&mut self.cancelled)",
        "generation::Options { max_new_tokens:MAX_NEW_TOKENS },&mut self.cancelled)",
    ),
    "request-token-bound-increased": (
        "records::inference_tokens(request,MAX_INPUT,MAX_NEW_TOKENS as u32)",
        "records::inference_tokens(request,MAX_INPUT,MAX_NEW_TOKENS as u32+1)",
    ),
    "request-input-bound-increased": (
        INPUT_BOUND_CHECKS,
        INPUT_BOUND_CHECKS.replace("MAX_INPUT", "MAX_INPUT+1"),
    ),
    "model-source-skips-supplied-prefix": (
        "let decoder=match Decoder::from_bf16_bytes(weights,cache,CONTEXT) {",
        "if weights.len()<2 { return Err(()); }\n"
        "        let decoder=match Decoder::from_bf16_bytes(&weights[2..],cache,CONTEXT) {",
    ),
    "model-format-substituted": (
        "Decoder::from_bf16_bytes(weights,cache,CONTEXT)",
        "Decoder::from_le_bytes(weights,cache,CONTEXT)",
    ),
    "successful-prefix-length-substituted": (
        "                    Completion::Complete(c.bytes)\n",
        "                    Completion::Complete(0)\n",
    ),
    "cancelled-result-claims-success": (
        "                    Completion::Cancelled\n                }",
        "                    Completion::Complete(0)\n                }",
    ),
    "error-result-claims-success": (
        "                Completion::Rejected\n            },",
        "                Completion::Complete(0)\n            },",
    ),
    "invalid-request-retains-old-output": (
        "tokenizer::clear_u8(output);",
        "// Mutant retains caller output on invalid-request early return.",
    ),
}
SERVICE_MUTATIONS = {
    "receipt-bound-to-handshake-instead-of-response": (
        "incoming.take(n),P::digest(events[2].bytes())@)",
        "incoming.take(n),P::digest(events[1].bytes())@)",
    ),
    "model-invocation-receives-request-id-byte": (
        "calls==prior.push((request.skip(9),output,completion))",
        "calls==prior.push((request.skip(8),output,completion))",
    ),
    "wire-drops-first-ciphertext-byte": (
        "#[trigger] incoming.take(n),P::digest(events[2].bytes())@)",
        "#[trigger] incoming.take(n).skip(1),P::digest(events[2].bytes())@)",
    ),
    "service-substitutes-deployment": (
        "effects::serve(io,primitives,producer,deployment,maximum_request,maximum_response,",
        "effects::serve(io,primitives,producer,&[[0u8;32];4],maximum_request,maximum_response,",
    ),
    "service-loses-authenticated-input": (
        "offer,incoming,request,response,encrypted);",
        "offer,incoming,request,response,encrypted);\n"
        "    if incoming.len()>0 { incoming[0]=0; }",
    ),
    "service-allows-second-invocation": (
        "    let report=effects::serve(io,primitives,producer,deployment,maximum_request,maximum_response,",
        "    let _first=effects::serve(io,primitives,producer,deployment,maximum_request,maximum_response,\n"
        "        offer,incoming,request,response,encrypted);\n"
        "    let report=effects::serve(io,primitives,producer,deployment,maximum_request,maximum_response,",
    ),
}
CLIENT_MUTATIONS = {
    "paired-driver-substitutes-server-request": (
        "event,input:packet_in@.take(n),prior:",
        "event,input:packet_in@.take(n).skip(1),prior:",
    ),
    "receipt-match-drops-opened-plaintext": (
        "ciphertext==received && plaintext==opened",
        "ciphertext==received",
    ),
    "receipt-hashes-inbound-request": (
        "r.events[1].bytes()==D::digest(send.event.bytes())@",
        "r.events[1].bytes()==D::digest(send.input)@",
    ),
}
STARTUP_MUTATIONS = {
    "authenticated-constructor-substitutes-empty-weights": (
        "Self::new(model.bytes(),cache,buffers,cancelled)",
        "Self::new(&[],cache,buffers,cancelled)",
    ),
    "startup-loads-against-tokenizer-digest": (
        "artifact_loader::load(loader,expected,maximum,&deployment[1])",
        "artifact_loader::load(loader,expected,maximum,&deployment[2])",
    ),
    "startup-serves-a-different-deployment": (
        "service::serve(io,sp,&mut producer,deployment,",
        "service::serve(io,sp,&mut producer,&[[0u8;32];4],",
    ),
    "startup-model-skips-first-bf16": (
        "let weights=decoder::bf16_weights(bytes);",
        "let weights=decoder::bf16_weights(bytes.skip(2));",
    ),
    "startup-offer-attributes-the-wrong-field": (
        "report.events@[0].bytes().subrange(68,100)",
        "report.events@[0].bytes().subrange(36,68)",
    ),
    "startup-approval-binds-the-wrong-slot": (
        "ensures L::hash_model(bytes)==expected.deployment@[1]",
        "ensures L::hash_model(bytes)==expected.deployment@[2]",
    ),
}
SEMANTIC_FAILURES = (
    "postcondition not satisfied", "invariant not satisfied", "assertion failed",
    "precondition not satisfied",
)


def check_native_startup():
    """Exercise the source-inventory anchors at the unverified OS/wrapper boundary."""
    gate = runpy.run_path(str(ROOT / "assurance/check.py"))
    inventory = json.loads((ROOT / "assurance/tcb.json").read_text())
    gate["validate"](inventory)
    cases = [
        ("manifest-model-source", "tee/nitro/src/config.rs",
         "model: hex(&self.model_sha256)?", "model: hex(&self.tokenizer_sha256)?"),
        ("loader-digest-slot", "tee/nitro/src/bin/service.rs",
         "        identity.model,\n", "        identity.tokenizer,\n"),
        ("worker-substitutes-empty-model", "tee/nitro/src/bin/service.rs",
         "workspace.producer(model.bytes(),||", "workspace.producer(&[],||"),
        ("capability-substitutes-bytes", "tee/src/artifacts.rs",
         "pub fn bytes(&self) -> &[u8] {\n        self.inner.bytes()",
         "pub fn bytes(&self) -> &[u8] {\n        &[]"),
        ("workspace-substitutes-bytes", "tee/nitro/src/inference.rs",
         "Producer::new(weights,&mut self.cache,text::Buffers {",
         "Producer::new(&[],&mut self.cache,text::Buffers {"),
        ("service-deployment-order", "tee/nitro/src/protocol.rs",
         "producer:&mut confined_producer::Producer<'_,F>,\n)->io::Result<()> {\n"
         "    let deployment=[identity.executable,identity.model,identity.tokenizer,identity.configuration];",
         "producer:&mut confined_producer::Producer<'_,F>,\n)->io::Result<()> {\n"
         "    let deployment=[identity.executable,identity.tokenizer,identity.model,identity.configuration];"),
    ]
    for name, path, old, new in cases:
        source = (ROOT / path).read_text()
        if source.count(old) != 1:
            raise SystemExit(f"{name}: native mutation anchor changed")
        try:
            gate["validate"](inventory, source_text_overrides={path: source.replace(old, new)})
        except gate["Invalid"] as error:
            if error.code != "missing-anchor":
                raise
        else:
            raise SystemExit(f"{name}: unexpected native field forwarding was accepted")
        print(f"native source control rejected: {name}", flush=True)


def main():
    check_native_startup()
    verifier = os.environ["ZDR_VERUS"]
    environment = os.environ.copy()
    environment["RUST_MIN_STACK"] = "67108864"
    logs = PRODUCER / "target/proof-regressions"
    logs.mkdir(parents=True, exist_ok=True)

    def run(name, command, timeout=360):
        try:
            result = subprocess.run(
                command, env=environment, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=timeout,
            )
        except subprocess.TimeoutExpired as error:
            raise SystemExit(f"{name}: verifier timeout is not proof rejection") from error
        (logs / (name + ".log")).write_text(result.stdout)
        return result

    def verified(name, command):
        # Full inference and boundary exports also compile their checked Rust crates.
        result = run(name, command, timeout=900)
        if result.returncode or "0 errors" not in result.stdout:
            raise SystemExit(f"{name}: unchanged proof/export failed:\n{result.stdout}")
        print(f"verified: {name}", flush=True)
        return result

    with tempfile.TemporaryDirectory(prefix="zdr-producer-proofs-") as temp:
        folder = Path(temp)
        shutil.copytree(ROOT / "src", folder / "src")
        shutil.copytree(ROOT / "models/tokenizer", folder / "models/tokenizer")
        shutil.copytree(ROOT / "proof/stdlib", folder / "proof/stdlib")
        shutil.copytree(ROOT / "tee/boundary/src", folder / "tee/boundary/src")
        shutil.copytree(PRODUCER / "src", folder / "tee/producer/src")
        (folder / "scripts").mkdir()
        shutil.copy2(ROOT / "scripts/verify-stdlib.sh", folder / "scripts/verify-stdlib.sh")
        source = folder / "tee/producer/src/lib.rs"
        original = source.read_text()
        service = folder / "tee/producer/src/service.rs"
        service_original = service.read_text()
        client = folder / "tee/producer/src/client_receipt.rs"
        client_original = client.read_text()
        startup = folder / "tee/producer/src/startup.rs"
        startup_original = startup.read_text()
        cases = [(name, source, original, before, after) for name, (before, after) in MUTATIONS.items()]
        cases += [(name, service, service_original, before, after) for name, (before, after) in SERVICE_MUTATIONS.items()]
        cases += [(name, client, client_original, before, after) for name, (before, after) in CLIENT_MUTATIONS.items()]
        cases += [(name, startup, startup_original, before, after) for name, (before, after) in STARTUP_MUTATIONS.items()]
        for name, _, text, before, _ in cases:
            if text.count(before) != 1:
                raise SystemExit(f"{name}: mutation anchor changed")

        exports = folder / "exports"
        verified("stdlib-premises", ["bash", str(folder / "scripts/verify-stdlib.sh"), str(exports)])
        base = [verifier, "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent"]
        std_import = [
            "--import", f"tokenizer_std_specs={exports / 'std.vir'}",
            "--extern", f"tokenizer_std_specs={exports / 'libtokenizer_std_specs.rlib'}",
            "-L", f"dependency={exports}",
        ]
        verified("inference-baseline", base + [
            "--crate-name", "confined_inference", "--cfg", 'feature="decoder"',
            "--cfg", 'feature="tokenizer"',
        ] + std_import + [
            "--export", str(exports / "inference.vir"), "--compile", "--out-dir", str(exports),
            str(folder / "src/lib.rs"),
        ])
        verified("boundary-baseline", base + [
            "--crate-name", "confined_boundary", "--export", str(exports / "boundary.vir"),
            "--compile", "--out-dir", str(exports), str(folder / "tee/boundary/src/lib.rs"),
        ])
        command = base + ["--crate-name", "confined_producer"] + std_import + [
            "--import", f"confined_inference={exports / 'inference.vir'}",
            "--extern", f"confined_inference={exports / 'libconfined_inference.rlib'}",
            "--import", f"confined_boundary={exports / 'boundary.vir'}",
            "--extern", f"confined_boundary={exports / 'libconfined_boundary.rlib'}",
            str(source),
        ]
        verified("producer-baseline", command)
        for name, path, text, before, after in cases:
            source.write_text(original)
            service.write_text(service_original)
            client.write_text(client_original)
            startup.write_text(startup_original)
            path.write_text(text.replace(before, after, 1))
            result = run(name, command)
            failed_obligations = re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", result.stdout)
            infrastructure_error = re.search(
                r"error\[E\d+\]|resource limit|rlimit|timed out|could not automatically infer triggers",
                result.stdout, re.IGNORECASE,
            )
            if result.returncode == 0 or infrastructure_error or not failed_obligations or not any(
                message in result.stdout for message in SEMANTIC_FAILURES
            ):
                raise SystemExit(f"{name}: expected semantic proof failure, got:\n{result.stdout}")
            print(f"rejected: {name}", flush=True)
    print(f"All {len(cases)} concrete producer/composition mutations rejected. Logs: {logs}")


if __name__ == "__main__":
    main()
