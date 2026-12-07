"""Exercise the enrolled client up to offer verification using only a loopback socket."""
import argparse
import json
import os
from pathlib import Path
import select
import socket
import struct
import subprocess
import tempfile

from addressed_reference import digest
from canonical_candidate_profile import MEASURED_IMAGES, select as select_role, supervised_evidence
from development_profiles import FIXTURE_CASES
from replay_session import WIDTHS, read_frames

HERE = Path(__file__).resolve().parent


def challenge(client, runner, policy, role, offer):
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(15)
        host, port = listener.getsockname()
        args = [*runner, client, policy, f"{host}:{port}", "2"]
        with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              env=dict(os.environ, V3_TRUSTED_CLIENT_ROLE=role)) as proc:
            try:
                if offer is None:
                    # A rejected policy must exit even with stdin held open.
                    proc.wait(timeout=15)
                    if select.select([listener], [], [], 0)[0]:
                        raise ValueError("invalid policy reached the relay")
                    nonce = None
                else:
                    with listener.accept()[0] as peer:
                        peer.settimeout(15)
                        with peer.makefile("rb") as incoming:
                            header = incoming.read(4)
                            if len(header) != 4 or int.from_bytes(header, "big") != WIDTHS[0][0]:
                                raise ValueError("different first frame")
                            nonce = incoming.read(WIDTHS[0][0])
                            if len(nonce) != WIDTHS[0][0]:
                                raise ValueError("truncated challenge")
                            peer.sendall(len(offer).to_bytes(4, "big") + offer)
                            if incoming.read(1):
                                raise ValueError("client continued past historical offer")
                    proc.wait(timeout=15)
                stdout, stderr = proc.communicate()
                if proc.returncode != 1 or stdout or stderr.strip() != b"nitro-client: request failed":
                    raise ValueError("unexpected pre-authentication client result")
                return nonce
            finally:
                if proc.poll() is None:
                    proc.kill()


def check(profile, client, encoder, policy, runner):
    evidence = supervised_evidence(profile)
    client_sha, encoder_sha, policy_sha = (digest(p) for p in (client, encoder, policy))
    enrolled = json.loads(policy.read_bytes())
    expected = {"manifest": evidence["manifest"], **{k.lower(): v for k, v in evidence["image"]["pcrs"].items()}}
    if enrolled != expected or enrolled["manifest"]["executable_sha256"] != evidence["service"]["sha256"]:
        raise ValueError("policy does not describe the enrolled service and PCRs")
    frames = read_frames((HERE/"dispatcher-cover-absolute-wait-fixture/public-frames.bin").read_bytes())
    challenges = {frames["challenge"]}
    with tempfile.TemporaryDirectory() as directory:
        invalid = Path(directory)/"debug.json"
        invalid.write_text(json.dumps(dict(enrolled, pcr0="00"*48)))
        for role in ("genuine", "cover"):
            select_role(role, client_sha, encoder_sha, policy_sha, 210, True, True,
                        Path("reference") if role == "cover" else None, profile)
            nonce = challenge(client, runner, policy, role, frames["offer"])
            if nonce in challenges:
                raise ValueError("reused observed challenge")
            challenges.add(nonce)
            challenge(client, runner, invalid, role, None)
    records = []
    for case in ("hello", "boundary64"):
        prompt = FIXTURE_CASES[case][0].encode()
        body = subprocess.run([*runner, encoder], input=prompt, capture_output=True, timeout=90, check=True).stdout
        if len(body) != 1052:
            raise ValueError("different encoded request length")
        magic, used, *ids = struct.unpack(">263I", body)
        if magic != 0x56335131 or not 0 < used <= len(ids) or any(i >= 151936 for i in ids) or any(ids[used:]):
            raise ValueError("invalid V3 request record")
        records.append(body)
    if records[0] == records[1]:
        raise ValueError("different control prompts encoded identically")
    return dict(profile=profile, external_client=client_sha, external_encoder=encoder_sha,
                policy_sha256=policy_sha, role_challenges=2, historical_offer_rejections=2,
                debug_policy_rejections_before_connect=2, valid_encoder_cases=["hello", "boundary64"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("encoder", type=Path)
    cli.add_argument("policy", type=Path)
    cli.add_argument("--candidate-profile", required=True, choices=tuple(MEASURED_IMAGES))
    cli.add_argument("--qemu", type=Path)
    args = cli.parse_args()
    print(json.dumps(check(args.candidate_profile, args.client.resolve(), args.encoder.resolve(),
                           args.policy.resolve(), [args.qemu] if args.qemu else []), indent=2))
