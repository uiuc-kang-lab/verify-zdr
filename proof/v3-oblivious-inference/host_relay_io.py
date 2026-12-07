"""Compare measured host relay charges at matched successful-profile wire lengths."""
import argparse
import hashlib
import json
import struct
from pathlib import Path

import host_exchange_envelope as envelope
from host_task_lifecycle import replay
from replay_session import NAMES, WIDTHS


def analyze(path, lifetime):
    archived = json.loads((path / "replay.json").read_bytes())
    challenge, offer, completion = ((path / name).read_bytes() for name in
                                    ("service-challenge.bin", "service-offer.bin", "completion.cose"))
    if (challenge.hex() != archived["service_challenge"] or
            hashlib.sha256(offer).hexdigest() != archived["service_offer_sha256"] or
            hashlib.sha256(completion).hexdigest() != archived["completion_sha256"]):
        raise ValueError("archive bytes disagree with epoch replay")
    # Canonical ZTO1 public limits and NSM document length (tee/boundary/src/offer.rs).
    if len(offer) < 176 or offer[:4] != b"ZTO1":
        raise ValueError("invalid public service offer")
    request_cap, response_cap, evidence_len = struct.unpack_from(">III", offer, 164)
    if evidence_len != len(offer) - 176 or (request_cap, response_cap) != (1052, 16):
        raise ValueError("offer differs from the enrolled fixed-width channel")
    sizes = []
    for i, (low, high) in enumerate(WIDTHS):
        if i >= 2 and low != high:
            raise ValueError("post-offer width is not fixed")
        size = (len(challenge), len(offer))[i] if i < 2 else low
        if not low <= size <= high:
            raise ValueError("frame outside enrolled profile")
        sizes.append(size + 4)
    # Inner metadata, padded body's length word, AEAD tag and outer length word.
    if (sizes[NAMES.index("request")], sizes[NAMES.index("response")]) != (
            request_cap + 9 + 4 + 16 + 4, response_cap + 10 + 4 + 16 + 4):
        raise ValueError("profile and signed offer disagree on ciphertext lengths")
    tasks = replay(json.loads((path / "host-lifecycle.json").read_bytes()))
    proxy = tasks[lifetime["proxy_birth"]]["instructions"]
    workers = [tasks[b]["instructions"] for b in lifetime["copy_births"]]
    total = lifetime["instructions"]["inside"]
    if proxy + sum(workers) != total:
        raise ValueError("relay charges disagree with complete lifetimes")
    return dict(wire_bytes=dict(zip(NAMES, sizes)), post_offer_up=sum(sizes[2::2]),
                post_offer_down=sum(sizes[3::2]), control_completion_bytes=4 + len(completion),
                proxy=proxy, workers=sum(workers), total=total)


def compare(admitted, refused):
    if admitted["wire_bytes"] != refused["wire_bytes"]:
        raise ValueError("relay widths differ across arms")
    return {k: refused[k] - admitted[k] for k in ("proxy", "workers", "total")}


def certified(archive, identity, recipient_verifier, service_verifier):
    lifetimes = envelope.certified(archive, identity, recipient_verifier, service_verifier)
    arms = {arm: analyze(archive / ("counted-" + arm), lifetime) for arm, lifetime in lifetimes.items()}
    return dict(**arms, refused_minus_admitted=compare(**arms))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "identity", "recipient_verifier", "service_verifier"):
        cli.add_argument(arg, type=Path)
    print(json.dumps(certified(**vars(cli.parse_args())), indent=2))
