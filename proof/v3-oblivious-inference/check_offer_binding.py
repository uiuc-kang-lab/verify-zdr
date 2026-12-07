"""Compare authenticated fixture report data with a hash of public wire fields."""
import argparse
from datetime import datetime
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

from development_profiles import SEPARATE_DEADLINES_POLICY
from replay_session import NAMES, VERIFIER, WIDTHS

HERE = Path(__file__).resolve().parent


def check_certificate_links(extract, offer):
    from cryptography import x509
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives import hashes
    from cryptography.hazmat.primitives.asymmetric import ec

    rows = subprocess.check_output([extract, "--certificate-chain"], input=offer).splitlines()
    chain = [x509.load_der_x509_certificate(bytes.fromhex(row.decode())) for row in rows]
    assert len(chain) == 5
    for parent, child in zip(chain, chain[1:]):
        key = parent.public_key()
        algorithm = ec.ECDSA(hashes.SHA384())
        key.verify(child.signature, child.tbs_certificate_bytes, algorithm)
        changed = child.signature[:-1] + bytes([child.signature[-1] ^ 1])
        try:
            key.verify(changed, child.tbs_certificate_bytes, algorithm)
        except InvalidSignature:
            continue
        raise AssertionError("altered certificate signature verified")


def check_live_clock(folder, earliest, latest):
    # Completed receiver exchanges retain the paired clock sample.
    report = "summary.json" if (folder / "summary.json").exists() else "owner.json"
    owner = json.loads((folder / report).read_bytes())
    event = owner.get("receiver", {})
    clock = event.get("clock")
    if "-accepted-" not in folder.name:
        assert clock is None
        return
    assert event["pid"] == owner["client_pid"]
    trace = json.loads((folder / "transport.json").read_bytes())
    challenge = trace["challenge_forwarded_ns"]
    first = trace["first_forwarded_ns"]
    before = event["returned_ns"]
    after = clock["after_monotonic_ns"]
    sample = clock["sample_realtime_ns"]
    assert 0 < challenge <= trace["offer_forwarded_ns"] <= first <= before <= after
    # The observer forwards the offer after recording the challenge. Its
    # post-send offer timestamp could already be later than the client read.
    low = sample + challenge - after
    high = sample + first - before
    unit = 10**9
    early_margin = low - earliest * unit
    late_margin = (latest + 1) * unit - 1 - high
    assert min(early_margin, late_margin) >= 0
    print(f"{folder.name}: client clock offset change may range from "
          f"-{early_margin} to +{late_margin} ns; zero-change bracket width {high-low} ns")
    return low, high


def sampled_second(trace, pid):
    lines = trace.splitlines()
    declaration, = (line for line in lines if line.startswith("# probe: "))
    assert re.fullmatch(r"# probe: p:v3clock_[a-f0-9]{32}/clock_return [^ ]+/nitro-client:0x0*a7cd86 "
                        r"tag=%ax:u64 second=%dx:u64", declaration)
    counts, = (line for line in lines if line.startswith("# entries-in-buffer/entries-written:"))
    assert counts.split()[2] == "1/1"
    event, = (line.strip() for line in lines if line.strip() and not line.startswith("#"))
    hit = re.fullmatch(r"nitro-client-(\d+)\s+\[\d+\]\s+\S+\s+[0-9.]+: clock_return: "
                       r"\(0x[0-9a-f]+\) tag=1 second=(\d+)", event)
    assert hit and int(hit[1]) == pid
    return int(hit[2])


def replay(folder, verifier, extract, sweep):
    with (folder / "public-frames.bin").open("rb") as stream:
        frames = []
        for name, (lo, hi) in zip(NAMES[:2], WIDTHS):
            header = stream.read(4)
            size = int.from_bytes(header, "big")
            body = stream.read(size) if lo <= size <= hi else b""
            if len(header) != 4 or not lo <= size <= hi or len(body) != size:
                raise ValueError(f"incomplete {name} in {folder}")
            frames.append(body)
    nonce, offer = frames
    policy = folder / "policy.json"
    assert sha256(policy.read_bytes()).hexdigest() == SEPARATE_DEADLINES_POLICY
    run_record = json.loads((folder / "result.json").read_bytes())
    finish = run_record["finished_utc"]
    at = str(int(datetime.fromisoformat(finish).timestamp()))
    receipt = json.loads(subprocess.check_output([verifier, policy, nonce.hex(), at], input=offer))
    assert receipt["offer_sha256"] == sha256(offer).hexdigest() and receipt["challenge"] == nonce.hex()
    assert receipt["responder_key"] == offer[4:36].hex()
    dep = sha256(b"zdr-tee/deployment-identity/v1\0" + offer[36:164]).digest()

    def binding(challenge, key):
        return sha256(b"confined-tee/attested-channel/v1\0Noise_NK_25519_ChaChaPoly_SHA256"
                      + challenge + key + dep).digest()

    expected = binding(nonce, offer[4:36])
    configuration = subprocess.check_output([extract, "--configuration"], input=offer)
    assert len(configuration) == 106 and configuration[-8:] == offer[164:172]
    assert sha256(configuration).digest() == offer[132:164]
    manifest = json.loads(policy.read_bytes())["manifest"]
    assert offer[36:132] == b"".join(bytes.fromhex(manifest[key]) for key in
                                     ("executable_sha256", "model_sha256", "tokenizer_sha256"))
    policy_record = json.loads(policy.read_bytes())
    domain = b"confined-nitro/pcr012/v1\0"
    measurement_input = subprocess.check_output([extract, "--measurement"], input=offer)
    registers = [bytes.fromhex(policy_record[f"pcr{i}"]) for i in range(3)]
    assert len(measurement_input) == 169 and measurement_input == domain + b"".join(registers)
    # Change one public policy field at a time while holding the signed offer,
    # nonce and verification second fixed.
    with tempfile.TemporaryDirectory() as temp:
        wrong = Path(temp) / "policy.json"
        for field in ("model_sha256", "pcr0", "pcr1", "pcr2"):
            changed_policy = json.loads(policy.read_bytes())
            section = changed_policy["manifest"] if field == "model_sha256" else changed_policy
            value = bytes.fromhex(section[field])
            section[field] = (bytes([value[0] ^ 1]) + value[1:]).hex()
            if field != "model_sha256":
                changed_input = domain + b"".join(bytes.fromhex(changed_policy[f"pcr{i}"]) for i in range(3))
                assert sha256(measurement_input).digest() != sha256(changed_input).digest()
            wrong.write_text(json.dumps(changed_policy))
            refused = subprocess.run([verifier, wrong, nonce.hex(), at], input=offer, capture_output=True)
            assert refused.returncode == 1 and not refused.stdout
            assert refused.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    payload_start = int(subprocess.check_output([extract, "--payload-offset"], input=offer))
    assert 176 < payload_start < len(offer) - 96 and offer[payload_start] >> 5 == 5
    for start, replacement in ((176, b"\xff"), (payload_start, b"\xa0"),
                               (len(offer) - 96, bytes(48)), (len(offer) - 48, bytes([255]) * 48)):
        modified = offer[:start] + replacement + offer[start + len(replacement):]
        assert modified != offer
        refused = subprocess.run([verifier, policy, nonce.hex(), at], input=modified, capture_output=True)
        assert refused.returncode == 1 and not refused.stdout
        assert refused.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    changed_signature = offer[:-1] + bytes([offer[-1] ^ 1])
    refused = subprocess.run([verifier, policy, nonce.hex(), at], input=changed_signature, capture_output=True)
    assert refused.returncode == 1 and not refused.stdout
    assert refused.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    check_certificate_links(extract, offer)
    child_issuers = subprocess.check_output([extract, "--child-issuer-offsets"], input=offer).splitlines()
    assert child_issuers
    for position in map(int, child_issuers):
        assert payload_start < position < len(offer) - 96
        changed = offer[:position] + bytes([offer[position] ^ 1]) + offer[position+1:]
        refused = subprocess.run([verifier, policy, nonce.hex(), at], input=changed, capture_output=True)
        assert refused.returncode == 1 and not refused.stdout
        assert refused.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    fields = subprocess.check_output([extract, "--clock"], input=offer)
    assert fields[:32] == expected and len(fields)>=72 and (len(fields)-40)%16==0
    timestamp = int.from_bytes(fields[32:40],"big")
    assert timestamp > 0
    periods = [(int.from_bytes(fields[i:i+8], "big"), int.from_bytes(fields[i+8:i+16], "big"))
               for i in range(40, len(fields), 16)]
    limit = 1 << 64
    fresh_begin = (timestamp - 30000 + 999) // 1000
    fresh_end = (timestamp + 300000) // 1000
    conversion_end = (limit - 1) // 1000
    starts, ends = zip(*periods)
    earliest = max(0, fresh_begin, *starts)
    latest = min(conversion_end, fresh_end, *ends)
    assert earliest <= int(at) <= latest

    anchor = (HERE.parents[1] / "tee/nitro/aws-root.der").read_bytes()
    assert offer.count(anchor) == 1
    pos = offer.index(anchor) + len(anchor) - 1
    wrong_root = offer[:pos] + bytes([offer[pos] ^ 1]) + offer[pos + 1:]
    for record, second, diagnostic in ((wrong_root, int(at), b"Path(Root)"),
                                       (offer, fresh_end + 1, b"Freshness"),
                                       (wrong_root, fresh_begin - 1, b"Freshness")):
        assert subprocess.check_output([extract, "--early-rejection", str(second)], input=record).strip() == diagnostic
        refused = subprocess.run([verifier, policy, nonce.hex(), str(second)], input=record, capture_output=True)
        assert refused.returncode == 1 and not refused.stdout
        assert refused.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    baseline = check_live_clock(folder, earliest, latest)
    if folder.name.startswith("sampled-clock-"):
        name = "owner.json" if "-cover-" in folder.name else "summary.json"
        owner = json.loads((folder / name).read_bytes())
        public_launch = json.loads((folder / "public-launch.json").read_bytes())
        assert public_launch["client_pid"] == owner["client_pid"]
        assert public_launch["deadline_ns"] == owner["deadline_ns"]
        live, = run_record["running"]
        assert live["State"] == "RUNNING" and live["Flags"] == "NONE"
        assert live["EnclaveID"] == run_record["launch"]["EnclaveID"]
        trusted = json.loads(policy.read_bytes())
        assert all(live["Measurements"][key] == trusted[key.lower()] for key in ("PCR0", "PCR1", "PCR2"))
        second = sampled_second((folder / "verification-clock.trace").read_text(), owner["client_pid"])
        assert earliest <= second <= latest
        observed = json.loads(subprocess.check_output([verifier, policy, nonce.hex(), str(second)], input=offer))
        assert observed == dict(receipt, verification_time=second)
        low, high = baseline
        delta_low = second * 10**9 - high
        delta_high = (second + 1) * 10**9 - 1 - low
        print(f"{folder.name}: observed second {second}, signed window [{earliest}, {latest}], "
              f"offset change in [{delta_low}, {delta_high}] ns")

    # Half-open cells split at each individual comparison's change point.
    # Keep both endpoints, including epoch zero and the last u64 second.
    cuts = {0, limit, max(0, fresh_begin), fresh_end + 1, conversion_end + 1,
            *starts, *(end + 1 for end in ends)}
    ordered = sorted(cuts)
    seconds = {endpoint for lo, stop in zip(ordered, ordered[1:])
               for endpoint in (lo, stop - 1)}
    if sweep:
        seconds.update(range(earliest, latest + 1))
    for second in sorted(seconds):
        run = subprocess.run([verifier, policy, nonce.hex(), str(second)], input=offer,
                             capture_output=True)
        if earliest <= second <= latest:
            run.check_returncode()
            assert json.loads(run.stdout) == dict(receipt, verification_time=second)
        else:
            assert run.returncode == 1 and not run.stdout
            assert run.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    changed = bytes([nonce[0] ^ 1]) + nonce[1:]
    changed_key = offer[:4] + bytes([offer[4] ^ 1]) + offer[5:]
    for challenge, record in ((changed, offer), (nonce, changed_key)):
        assert binding(challenge, record[4:36]) != fields[:32] and record[176:] == offer[176:]
        bad = subprocess.run([verifier, policy, challenge.hex(), at], input=record, capture_output=True)
        assert bad.returncode == 1 and not bad.stdout
        assert bad.stderr.strip() == b"verify-public-offer: Nitro evidence or client policy rejected the offer"
    signed_second = timestamp // 1000
    rejected_count = sum(t < earliest or t > latest for t in seconds)
    return (latest - earliest + 1, earliest - signed_second, latest - signed_second,
            earliest - int(at), latest - int(at), len(ordered) - 1, rejected_count)


def check(exports, verifier, sweep=False):
    if sha256(verifier.read_bytes()).hexdigest() != VERIFIER:
        raise ValueError("unexpected offer verifier")
    with tempfile.TemporaryDirectory() as tmp:
        extract = Path(tmp) / "offer-report-data"
        subprocess.run([os.environ["ZDR_VERUS"], "--compile", "--import", f"confined_boundary={exports}/boundary.vir",
                        "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
                        HERE / "offer_report_data.rs", "-o", extract], check=True)
        from check_bpe_tables_native import accepted_pair
        from placed_notification_capture import check_pair
        from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT
        cover, genuine = (HERE / f"sampled-clock-accepted-{role}-fixture" for role in ("cover", "genuine"))
        accepted_pair(cover, genuine, verifier, pin=EARLY_CUTOFF_CLIENT, require_receiver=True)
        check_pair(cover, genuine, EARLY_CUTOFF_CLIENT)
        for profile,count in (("preloaded-input",10),("early-cutoff",6),("sampled-clock",2)):
            paths = sorted(HERE.glob(f"{profile}-*-fixture/public-frames.bin"))
            assert len(paths) == count
            windows = [replay(path.parent, verifier, extract, sweep) for path in paths]
            counts, signed_lo, signed_hi, end_lo, end_hi, cells, rejections = zip(*windows)
            print(f"{profile}: {min(counts)}–{max(counts)} valid whole seconds per offer; "
                  f"common offsets from signed second [{max(signed_lo):+}, {min(signed_hi):+}] and "
                  f"from launch end [{max(end_lo):+}, {min(end_hi):+}] seconds")
            print(f"{profile}: {sum(cells)} clock cells, {sum(rejections)} out-of-window replays rejected")
            print(f"{profile}: {count} signed bindings matched, {count} changed challenges, "
                  f"{count} changed keys, {3 * count} changed PCR policies and {4 * count} malformed evidence records rejected")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("exports",type=Path)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("--sweep", action="store_true", help="replay every whole second in each clock window")
    args = cli.parse_args()
    check(args.exports, args.verifier, args.sweep)
