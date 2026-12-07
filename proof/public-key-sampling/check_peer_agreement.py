#!/usr/bin/env python3
"""Check the selected Dalek ladder against RFC 7748 for every pair of 32-byte inputs."""
import argparse
import fcntl
import json
import os
import sys
import tempfile
from pathlib import Path

import check_rfc7748_quotient as quotient
import ladder_sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = ROOT / "experiments/static-sha256"
ARTICLES = (NATIVE / "noise_dh_zero_peer.ml", HERE / "rfc7748_canonical_peer.ml",
            HERE / "rfc7748_all_peers.ml", HERE / "rfc7748_honest_shared.ml", HERE / "rfc7748_native_shared.ml")
THEOREMS = ("DALEK_RFC7748_CANONICAL_PEER", "DALEK_RFC7748_ALL_PEERS", "RFC7748_PEER_NUMERICAL_ACTION",
            "RFC7748_HONEST_SHARED", "DALEK_HONEST_SHARED")
EXPECTED = r"""
let () =
  let all = `!raw peer:int256. x25519_rfc7748_value raw peer = rfcx25519(val raw,val peer)` in
  let honest = `!a b. rfcx25519(a,rfcx25519(b,9)) = rfcx25519(b,rfcx25519(a,9)) /\
                      ~(rfcx25519(a,rfcx25519(b,9)) = 0)` in
  let model = `!a b:int256.
      x25519_rfc7748_value a (word(x25519_rfc7748_value b (word 9))) =
      x25519_rfc7748_value b (word(x25519_rfc7748_value a (word 9))) /\
      ~(x25519_rfc7748_value a (word(x25519_rfc7748_value b (word 9))) = 0)` in
  List.iter (fun (th,t) -> if not(aconv (concl th) t) then failwith "incorrect X25519 agreement conclusion")
    [DALEK_RFC7748_ALL_PEERS,all; RFC7748_HONEST_SHARED,honest; DALEK_HONEST_SHARED,model];;
"""


def replay(tools, output, fetch, timeout):
    native = quotient.integration.native
    tools.mkdir(parents=True, exist_ok=True)
    output.mkdir(parents=True, exist_ok=True)
    with (tools / ".native-wipe.lock").open("a") as tools_lock, (output / ".agreement.lock").open("a") as out_lock:
        for lock in (tools_lock, out_lock):
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        receipt = output / "receipt.json"
        receipt.unlink(missing_ok=True)
        work = Path(tempfile.mkdtemp(prefix="proof-", dir=output))
        ladder, lineage = ladder_sources.prepare(work)
        statement = work / "expected.ml"
        statement.write_text(quotient.EXPECTED + ladder_sources.EXPECTED + EXPECTED)
        sources = [quotient.ARTICLE, quotient.ENCODING, *ladder, *ARTICLES, statement]
        names = (*quotient.THEOREMS, *ladder_sources.THEOREMS, *THEOREMS)
        inputs = [*sources, *lineage, Path(__file__), Path(quotient.__file__), Path(quotient.integration.__file__),
                  Path(native.__file__), Path(native.reuse.__file__), Path(sys.executable).resolve(),
                  ROOT / "proof/crypto-reuse/curves/lock.json"]
        result = quotient.integration.replay_kernel(tools, work, fetch, timeout, {str(p): native.sha(p) for p in inputs},
                                                    sources, names, {})
        result.update(selected_dalek_ladder=True, all_peer_encodings=True, honest_pair_nonzero=True)
        temp = receipt.with_suffix(".tmp")
        temp.write_text(json.dumps(result, indent=2) + "\n")
        os.replace(temp, receipt)
        return receipt


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tools", required=True, type=Path)
    p.add_argument("--output", type=Path, default=ROOT / "target/rfc7748-peer-agreement")
    p.add_argument("--fetch", action="store_true")
    p.add_argument("--timeout-seconds", type=int, default=14400)
    args = p.parse_args()
    tools, output = args.tools.resolve(), args.output.resolve()
    if tools.is_relative_to(output) or output.is_relative_to(tools) or args.timeout_seconds <= 0:
        p.error("choose separate tools and output directories and a positive timeout")
    print(replay(tools, output, args.fetch, args.timeout_seconds))
