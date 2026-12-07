#!/usr/bin/env python3
"""Verify the selected AES-256 reseed and the conditional law of its next private draws."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAF = Path("proof/client-ctr-post-reseed-law")
NATIVE = "proof/client-ctr-reseed-transition/evidence.json"
FIRST = "proof/client-ctr-first-return-law/evidence.json"
PINS = {NATIVE: "a6ff86efa8b18bc21a578ca955dafd8818f8baf73d37a9557e25012c67d11bd0",
        FIRST: "80da3a553376b9b7c506891f4cb1602cab9dd2e3217769e87339475ef7dddc4a"}
LAW = "proof/client-p384-retained-draw/law.rs"
LAW_PREFIX = "cf88fa046f0d296dbb410c3347aaa07327aa867204736ecb88dbad9d811c8b79"
LAW_STAGED = "b111fc76af7f4bf48f7d121c2026c9e7038b4e86e3c295067b9eebb380a0c1ed"
LOCAL = ("expose", "deck", "fibers", "past", "joint", "nativecut")
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify(verus, work, control=None):
    options = ["--no-cheating"] if control is None else [
        "--verify-only-module", control[0], "--verify-function", "*" + control[1]]
    # Keep diagnostic progress readable while the finite-sum proofs run.
    report = work / "verus.log"
    with report.open("w") as output:
        result = subprocess.run([verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent",
                                 "--rlimit", "25", *options, "main.rs"], cwd=work, text=True,
                                stdout=output, stderr=subprocess.STDOUT, timeout=900)
    log = report.read_text()
    match = re.search(r"verification results:: (\d+) verified, (\d+) errors?", log)
    require(match is not None, "missing proof result\n" + log[-1900:])
    count, errors = map(int, match.groups())
    if control is None:
        require(result.returncode == errors == 0 and count > 130 and "partial verification" not in log,
                "strict proof failed\n" + log[-2300:])
    else:
        require(result.returncode != 0 and errors > 0 and control[0] + ".rs:" in log
                and any(t in log for t in ("postcondition not satisfied", "assertion failed"))
                and "resource limit" not in log and "timed out" not in log, "incorrect control result\n" + log[-1900:])
    return count


def verus_checks(verus, root, first, inputs, work):
    names = []
    for path, pin in first["inputs_sha256"].items():
        if path.endswith(".rs"):
            require(sha(root / path) == pin, "different parent theorem " + path)
            article = (root / path).read_bytes()
            if path == LAW:
                # The following scalar measure uses alphabet, classified, next,
                # real_prefix and power. Preserve their original proof bodies.
                split = b"// Sum the original transition over every possible next word;"
                require(article.count(split) == 1, "different ancestor model boundary")
                prefix = article.split(split)[0]
                require(len(prefix) == 2910 and hashlib.sha256(prefix).hexdigest() == LAW_PREFIX,
                        "different retained original declarations")
                article = prefix + b"} // verus!\n"
                require(hashlib.sha256(article).hexdigest() == LAW_STAGED, "different staged ancestor module")
            (work / Path(path).name).write_bytes(article)
            inputs[path] = pin
            names.append(Path(path).stem)
    for name in LOCAL:
        (work / (name + ".rs")).write_bytes((HERE / (name + ".rs")).read_bytes())
    staged = {n: sha(work / (n + ".rs")) for n in (*names, *LOCAL)}
    (work / "main.rs").write_text("".join("mod " + s + ";\n" for s in (*names, *LOCAL)) + "fn main() {}\n")
    print("Checking full native-cut measure", flush=True)
    count = verify(verus, work)
    controls = {}
    for name, module, fn, old, new in (
        ("change_native_DF_header_output_length", "nativecut", "measured_inputs",
         "0x2000000030u128<<64", "0x2000000031u128<<64"),
        ("discard_a_previously_queried_cell", "expose", "old_query",
         "ensures (f.f)(x)==read(s,x)", "ensures (f.f)(x)!=read(s,x)"),
        ("redraw_the_second_chain_input", "expose", "real_chain",
         "(f.f)(c.y)==c.z", "(f.f)(c.y)!=c.z"),
        ("discount_a_forced_reserved_key", "fibers", "covered",
         "bad(s,x,m,seq![t],span(s))==span(s)", "bad(s,x,m,seq![t],span(s))<span(s)"),
        ("discard_row_weight_on_a_collision", "joint", "add_bound",
         "+(k+1-n)*small+n*big", "+(k+1-n)*small+(n-1)*big"),
    ):
        p = work / (module + ".rs")
        text = p.read_text()
        require(old in text, "different control source " + name)
        p.write_text(text.replace(old, new, 1))
        verify(verus, work, (module, fn))
        p.write_text(text)
        controls[name] = module + "::" + fn
    return count, controls, staged


def native_controls(raw, bind):
    from execution import Slice
    seg = Slice(raw, 0x4f1ecc).segments
    controls = {}
    for name, pc, old, new, diagnostic in (
        ("lose_BCC_input_offset", 0x4f2924, 0x11004108, 0x11000108, "original AES input BCC 2"),
        ("use_first_BCC_block_as_expansion_input", 0x4f2e38, 0x8b080283, 0xaa1403e3, "original AES input expand 1"),
        ("break_second_expansion_link", 0x4f2e58, 0xaa1403e3, 0x91004283, "original AES input expand 2"),
    ):
        [off] = [base + pc - va for va, _, base, n, flags in seg if flags == 5 and va <= pc < va + n]
        require(struct.unpack_from("<I", raw, off)[0] == old, "different native mutation source")
        changed = bytearray(raw)
        struct.pack_into("<I", changed, off, new)
        try:
            bind(bytes(changed))
        except ValueError as err:
            require(str(err).startswith(diagnostic + " at step"), "unexpected mutation diagnostic " + str(err))
        else:
            raise ValueError("accepted mutation " + name)
        controls[name] = hex(pc)
    return controls


def check(args, work):
    root = args.source.resolve()
    for path, pin in PINS.items():
        require(sha(root / path) == pin, "changed proof parent " + path)
    native, first = (json.loads((root / path).read_bytes()) for path in (NATIVE, FIRST))
    require(sha(args.elf) == CLIENT == native["client_sha256"] == first["client_sha256"]
            and native["source_revision"] == first["source_revision"]
            and first["experiment"]["reseeds"] == 0, "different client or next-draw experiment")
    sys.path[1:1] = [str(root / "proof" / p) for p in
                      ("client-p384-signature-input", "client-p384-field-add", "client-cose-signature",
                       "nsm-issuer", "client-p384")]
    import capstone, triton, mix, archive, finite
    from dispatch import integration
    paths = {n: getattr(args, n) for n in ("verus", "clang", "lld", "qemu")}
    paths.update({n: args.verus.parent / n for n in ("rust_verify", "vstd.vir", "z3")})
    paths.update(capstone=Path(capstone._cs._name), triton=Path(inspect.getfile(triton)))
    for p in paths["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():
            paths[p.name] = p
    tools = {k: sha(p) for k, p in paths.items()}
    require(all(native["tools_sha256"].get(k) == v for k, v in tools.items()), "changed proof tools")
    raw = args.elf.read_bytes()
    syms, _ = integration.native.elf.machine.symbols(raw)
    linked = {}
    for name in ("drbg_ctr_reseed", "ctr_update", "ctr_BCC_update", "EVP_CipherUpdate", "EVP_CipherInit_ex", "memcpy"):
        [s] = [s for s in syms if s["symbol"] == name and s["size"] > 0]
        pc, n = s["address"], s["size"]
        linked[name] = dict(pc=hex(pc), bytes=n, sha256=hashlib.sha256(integration.native.elf._linked_data(raw, pc, n, 5)).hexdigest())
    require(all(native["linked"][k] == linked[k] for k in ("drbg_ctr_reseed", "ctr_update")), "changed native reseed")
    measured = mix.bind(raw)
    traces = archive.run(args, root, work, CLIENT)
    for cpu, rows in traces.items():
        require([r["input_sha256"] for r in rows] == [r["input_sha256"] for r in native["native"][cpu]],
                "different public input " + cpu)
    controls = native_controls(raw, mix.bind)
    inputs = {}
    for module in tuple(sys.modules.values()):
        name = getattr(module, "__file__", "")
        if name and name.endswith(".py"):
            p = Path(name).resolve()
            if p.is_relative_to(root):
                inputs[str(p.relative_to(root))] = sha(p)
    for path in ("proof/client-p384-blinding-reserve/observations.py", "proof/client-p384/fixture.S",
                 "proof/client-p384/vectors.py", "experiments/arm64-client/profiles.json",
                 "tee/nitro/aws-root.der", "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[path] = sha(root / path)
    for name in ("check.py", "mix.py", "archive.py", "finite.py", "README.md", *(s + ".rs" for s in LOCAL)):
        inputs[str(LEAF / name)] = sha(HERE / name)
    count, formal_controls, staged = verus_checks(args.verus, root, first, inputs, work)
    collision = "C/[D*(D-1)]"
    return dict(schema="client-ctr-post-reseed-law-v1", parents_sha256=PINS, inputs_sha256=inputs,
                client_sha256=CLIENT, source_revision=native["source_revision"], tools_sha256=tools,
                ancestor_cut=dict(path=LAW, complete_sha256=inputs[LAW], prefix_bytes=2910, prefix_sha256=LAW_PREFIX,
                                  staged_sha256=staged["law"], referenced=["alphabet", "classified", "next", "real_prefix", "power"],
                                  excluded_full_alphabet_theorems=["retained_interval", "waiting_tail", "first_exhaustion",
                                                                  "potential_step", "potential_lower", "exhaustion_bound", "partition"]),
                staged_modules_sha256=staged, strict_verus_obligations=count, semantic_controls=controls | formal_controls,
                linked=linked, measured=measured, archived=traces, finite=finite.replay(), exact_rational_example=finite.examples(),
                result=dict(parent_bytes=32, derivation="AES-256 Block_Cipher_df", old_counter_blocks=3,
                            bcc_blocks=12, expander_chain=3, next_key="(A0 xor Y)||(A1 xor Z)",
                            next_iv="A2 xor W", minimum_remaining_blocks=3, horizon=[1, 100],
                            source_events=first["result"]["events"], exact_conditional_key_collision=collision,
                            regular_collision_rows="C<=F", untouched_table_rows="C<=F+(D-2)*I(self-loop key reserved)",
                            forced_prior_pair_rows="C=D*(D-1) for its reserved label",
                            post_draw_error="(O/T)*(n*(F+1)+n*(n-1)/2)/H",
                            combined_two_sided_event_error="c+(1-c)*post_draw_error", c=collision),
                scope=dict(returning_DF_on_32_byte_parent=True, complete_causal_ideal_history=True,
                           allows_derived_key_previously_queried=True, returned_seed_uniformity_required=False,
                           primitive_EVP_contract=True, private_storage_frame_contract=True,
                           future_no_reseed_required=True, real_AES_replacement=False, real_entropy_law=False,
                           operator_release=False, deployment_collision_bound=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("elf", "verus", "clang", "lld", "qemu"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--source", type=Path, default=HERE.parents[1])
    parser.add_argument("--work", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--check", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(dir=args.work, prefix="zdr-post-reseed-") as tmp:
        result = check(args, Path(tmp))
    payload = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.output:
        args.output.write_bytes(payload)
    else:
        require(args.check.read_bytes() == payload, "different post-reseed receipt")
    print(f"{result['strict_verus_obligations']} strict obligations, "
          f"{len(result['semantic_controls'])} rejected mutations, {result['measured']['instructions']} instructions")
