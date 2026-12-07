#!/usr/bin/env python3
"""Check stack effects on selected ARM64 text. No execution or process memory access."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENT = [
    "proof/model-decoder/kv-lifetime-evidence.json",
    "proof/model-decoder/generation-prefill-evidence.json",
    "proof/model-decoder/generation-emission-evidence.json",
    "proof/model-decoder/generation-cleanup-evidence.json",
    "proof/model-decoder/first-max-evidence.json",
    "proof/model-decoder/text-decode-evidence.json",
    "proof/native-service-record-sites/evidence.json",
]
NAMES = ["original", "framed"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def json_file(path):
    return json.loads(path.read_text())


def change(code, name, k, value):
    word = int(value).to_bytes(4, "little")
    b = code[name]
    return {**code, name: b[:k] + word + b[k + 4 :]}


def semantic_controls(raw, entry, image, table, bodies):
    from chat import bridge
    from check_writes import local
    from seal import PCS, cipher

    def test_body(n, k, word):
        out = change(bodies, n, k, word)
        return cipher({r: local(b, PCS[r]) for r, b in out.items()})

    # Duplicate a legitimate encoding with the wrong displacement, omit a
    # mandatory store, or weaken the register source. These arrays never run.
    def word(n, k):
        return int.from_bytes(bodies[n][k : k + 4], "little")

    cases = [
        (
            "lose_poly_zero_value",
            lambda: test_body("soft", 0xE8, word("soft", 0xE8) & ~31),
            "finalizer did not write zero",
        ),
        (
            "omit_deepest_clear_word",
            lambda: test_body("soft", 0x110, word("soft", 0x114)),
            "incomplete Poly1305 stack clear",
        ),
        (
            "repeat_snow_scrub_byte",
            lambda: test_body("snow", 0x388, word("snow", 0x384)),
            "incomplete strided Snow clear",
        ),
        (
            "skip_outer_clear",
            lambda: test_body("snow", 0x30C, 0x14000020),
            "different successful Snow tail",
        ),
        (
            "drop_aead_save_pair",
            lambda: test_body("aead", 0x10, 0xD503201F),
            "missing dominating store",
        ),
        # Encode STUR X29,[SP,#-32] at an actual store at the minimum
        # generation syscall depth. This defeats the common-coordinate bound
        # while remaining within the older graph's root-local -192 bound.
        (
            "deepen_poll_store",
            lambda: bridge(change(raw, "cp_c", 4, 0xF81E03FD), entry, image, table),
            "stack store reaches retired interval",
        ),
    ]
    result = {}
    for name, run, want in cases:
        try:
            run()
        except ValueError as exc:
            if want not in str(exc):
                raise ValueError(f"{name}: wrong diagnostic: {exc}") from exc
            result[name] = want
        else:
            raise ValueError(name + " was accepted")
    return result


def memory_queries(result, solver):
    from check_large_zero import solve
    from check_writes import require

    # Addresses are mathematical integers on the explicit mapped, nonwrapping
    # stack domain. The old byte is arbitrary. New values may equal old ones.
    lo, hi = result["retired_interval"]
    roots = result["terminal"]["public_chat_roots"]
    lowest = min(x["lowest_direct_stack_write"] for x in roots.values())
    sf = result["response_seal"]

    def within(pair, v):
        return f"(and (<= (+ C {pair[0]}) {v}) (< {v} (+ C {pair[1]})))"

    z = f"(or {within(sf['poly_wrapper_zero'][0], 'addr')} (and {within([sf['snow_sp'], sf['snow_sp'] + 128], 'addr')} (= (mod (- addr (+ C {sf['snow_sp']})) 4) 0)))"
    covered = [
        *sf["aead_saves"],
        *sf["aead_copy"],
        *sf["poly_wrapper_saves"],
        *sf["poly_wrapper_zero"],
    ]
    w = "(or " + " ".join(within(p, "addr") for p in covered) + " " + z + ")"
    after = (
        "(or "
        + " ".join(within(pair, "addr") for pair in sf["after_poly_stack_stores"])
        + ")"
    )
    stride = f"(and {within([sf['snow_sp'], sf['snow_sp'] + 128], 'addr')} (= (mod (- addr (+ C {sf['snow_sp']})) 4) 0))"
    poly = within(sf["poly_wrapper_zero"][0], "addr")
    definitions = f"""
(set-logic ALL)
(declare-const C Int)
(declare-const addr Int)
(declare-const store_start Int)
(declare-const exclusive_end Int)
(declare-const old_byte (_ BitVec 8))
(declare-const written_byte (_ BitVec 8))
(define-fun retired () Bool {within([lo, hi], "addr")})
(define-fun cleared () Bool {z})
(define-fun credited_store () Bool {w})
(define-fun return_byte () (_ BitVec 8)
  (ite {stride} #x00 (ite {after} written_byte (ite {poly} #x00 old_byte))))
(define-fun write_effect () (_ BitVec 8)
  (ite (and (<= store_start addr) (< addr exclusive_end)) written_byte old_byte))
"""
    checks = {
        "retired_equals_decoder_coordinates": f"(= retired (and (<= (- (+ C {sf['generation_sp']}) 8280) addr) (< addr (- (+ C {sf['generation_sp']}) 112))))",
        "normal_direct_stack_store_preserves_arbitrary_retired_byte": f"(=> (and retired (>= store_start (+ C {lowest}))) (= write_effect old_byte))",
        "separated_object_store_preserves_arbitrary_retired_byte": f"(=> (and retired (or (<= exclusive_end (+ C {lo})) (>= store_start (+ C {hi})))) (= write_effect old_byte))",
        "all_credited_writes_are_in_old_suffix": "(=> credited_store retired)",
        "all_zero_credits_are_written": "(=> cleared credited_store)",
        "last_writers_still_zero_after_subsequent_stack_effects": "(=> cleared (= return_byte #x00))",
    }
    script = (
        definitions
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {v}))(check-sat)(pop)\n" for v in checks.values()
        )
    )
    witnesses = {
        "known_write_outside_zero_set": "(and retired credited_store (not cleared) (distinct return_byte #x00))",
        "uncredited_suffix_byte": "(and retired (not credited_store) (distinct return_byte #x00))",
    }
    script += "".join(
        f"(push)(assert {condition})(check-sat)(pop)\n"
        for condition in witnesses.values()
    )
    require(
        solve(solver, script)
        == ["sat"] + ["unsat"] * len(checks) + ["sat"] * len(witnesses),
        "symbolic byte obligation failed",
    )
    return {
        "sat_domains": 1,
        "sat_footprint_witnesses": list(witnesses),
        "unsat_negations": list(checks),
        "smtlib_sha256": sha(script.encode()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("framed", type=Path)
    parser.add_argument("--source-root", type=Path, default=HERE.parents[1])
    parser.add_argument("--z3", default="z3")
    parser.add_argument(
        "--write", action="store_true", help="write the regenerated evidence.json"
    )
    args = parser.parse_args()
    root = args.source_root.resolve()
    sys.path.insert(0, str(root / "experiments/head-scratch-wipe"))
    from check_writes import integration, local, require
    from chat import bridge, GEN_SP, SUFFIX
    from seal import PCS, cipher, through_write
    from native_profile import catalog
    import generation_cleanup
    import capstone

    require(capstone.__version__ == "5.0.6", "unqualified Capstone")
    ver = subprocess.check_output([args.z3, "--version"], text=True).strip()
    require(ver.startswith("Z3 version 4.16.0 "), "unqualified solver")
    candidates = root / "experiments/head-scratch-wipe/session-layout.json"
    embedding = root / "proof/model-decoder/embedding-layout.json"
    selectors = json_file(candidates)
    selectors["model_step"] = json_file(embedding)["model_step"]
    sys.path.insert(0, str(root / "proof/native-service-record-sites"))
    graph_source = root / "proof/native-service-record-sites/graph.py"
    record = runpy.run_path(str(graph_source))
    prev = json_file(root / PARENT[0])
    require(
        prev["return"]["restored_stack_bytes"] == generation_cleanup.F
        and prev["return"]["unchanged_record_offsets"] == [24, 8192]
        and tuple(
            GEN_SP + o - generation_cleanup.F for o in generation_cleanup.OLD_SUFFIX
        )
        == SUFFIX,
        "different decoder suffix coordinates",
    )
    outputs = {}
    for tag, path in zip(NAMES, (args.original, args.framed)):
        image = path.read_bytes()
        h = sha(image)
        require(record["IMAGES"][tag] == h, "different service ELF")
        for name in PARENT[1:6]:
            require(
                json_file(root / name)["images"][tag]["elf_sha256"] == h,
                "different prior numerical ELF",
            )
        rec = record["graph"](image, h, root)
        histories = rec["ordinary_decision_histories"]["gate_accept"]
        require(
            any("model" in hist and "seal" in hist for hist in histories),
            "unbound model-to-seal route",
        )
        entries, raw = {}, {}
        for name, selector in selectors.items():
            table, entries[name], raw[name] = catalog(image, selector)
        bodies = {}
        for name, pc in PCS.items():
            hits = [s for s in table if s["address"] == pc and s["size"]]
            require(
                len(set(s["size"] for s in hits)) == 1,
                "missing or ambiguous native symbol",
            )
            bodies[name] = integration.native.elf._linked_data(
                image, pc, hits[0]["size"], 5
            )
        code = {n: local(b, PCS[n]) for n, b in bodies.items()}
        result = {
            "elf_sha256": h,
            "retired_interval": list(SUFFIX),
            "terminal": bridge(raw, entries, image, table),
            "response_seal": {**cipher(code), "generation_sp": GEN_SP},
            "selected_vtable_sha256": rec["cipher_table_sha256"],
            "response_bodies": {
                n: {"pc": hex(PCS[n]), "length": len(b), "sha256": sha(b)}
                for n, b in bodies.items()
            },
            "root_and_callee_bindings": {
                n: {"pc": e["pc"], "sha256": e["sha256"]} for n, e in entries.items()
            },
            "semantic_controls": semantic_controls(raw, entries, image, table, bodies),
        }
        worker_blob = integration.native.elf._linked_data(image, 0xB05CF4, 56, 5)
        vtable = integration.native.elf._linked_data(image, 0xBAE4F8, 56, 6)
        worker = local(worker_blob, 0xB05CF4)
        result["response_write_entry"] = {
            **through_write(code, worker, vtable),
            "worker_slice_sha256": sha(worker_blob),
        }
        altered = change(bodies, "set", 4, 0xA9007BFD)  # STP X29,X30,[SP]
        bad = {n: local(b, PCS[n]) for n, b in altered.items()}
        try:
            through_write(bad, worker, vtable)
        except ValueError as e:
            require(
                "unexpected instruction at 0x4" in str(e),
                "wrong setter control diagnostic",
            )
        else:
            raise ValueError("accepted redirected post-seal setter")
        result["semantic_controls"]["redirect_returning_setter_store"] = (
            "unexpected instruction at 0x4"
        )
        result["symbolic_memory"] = memory_queries(result, args.z3)
        outputs[tag] = result
    # Include all repository Python modules actually imported by the proof,
    # plus files executed by runpy or read as tables/contracts.
    used = {
        candidates,
        embedding,
        graph_source,
        root / "proof/native-client-record-sites/sites.py",
        # The ELF and curve loaders use standalone importlib module objects.
        root / "proof/compiler-pilot/check.py",
        root / "proof/crypto-reuse/curves/check.py",
        root / "proof/crypto-reuse/curves/lock.json",
        root / "proof/machine/check.py",
    }
    for m in tuple(sys.modules.values()):
        p = getattr(m, "__file__", None)
        if p and Path(p).resolve().is_relative_to(root):
            used.add(Path(p).resolve())
    used = {
        p for p in used if not p.is_relative_to(HERE) and p.suffix in (".py", ".json")
    }
    evidence = {
        "schema": 1,
        "method": "static AArch64 control-flow and stack/write analysis with symbolic byte obligations",
        "tools": {"Capstone": capstone.__version__, "Z3": ver},
        "parents_sha256": {n: sha((root / n).read_bytes()) for n in PARENT},
        "article_sha256": {
            n: sha((HERE / n).read_bytes()) for n in ("check.py", "chat.py", "seal.py")
        },
        "support_sha256": {
            str(p.relative_to(root)): sha(p.read_bytes()) for p in sorted(used)
        },
        "scope": {
            "private_nonwrapping_stack": True,
            "ordinary_helper_abi_and_separated_effects": True,
            "successful_last_attempt": True,
            "normal_response_seal_required_for_overwrite": True,
            "unwinding_or_external_thread_cancellation_after_transfer": False,
            "reads_live_process_data": False,
            "all_session_copies_erased": False,
        },
        "images": outputs,
    }
    target = HERE / "evidence.json"
    if args.write:
        target.write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
    else:
        require(json_file(target) == evidence, "frozen receipt and replay differ")
    print(
        "Both ARM64 images passed. 8,168 bytes at bounded-chat return; 256 credited writes and 88 final zero bytes through the response-write call entry."
    )


if __name__ == "__main__":
    main()
