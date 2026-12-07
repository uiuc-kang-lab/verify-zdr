"""Derive the unsigned development policy and replay the pinned ARM64 client under QEMU."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tee/release'))
import packaged_policy
import padded_qualification as padded

PACKAGE = ROOT / 'tee/nitro/deploy/package.py'
SAMPLE = ROOT / 'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'
CAPTURE = ROOT / 'proof/padded-joint-schedule/replay-evidence.json'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def reject(qemu, client, policy, offer):
    with socket.socket() as relay:
        relay.bind(('127.0.0.1', 0))
        relay.listen(1)
        relay.settimeout(15)
        address = '127.0.0.1:' + str(relay.getsockname()[1])
        with subprocess.Popen([qemu, client, policy, address, '1'], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                conn, _ = relay.accept()
                with conn, conn.makefile('rb') as wire:
                    conn.settimeout(15)
                    require(wire.read(4) == b'\0\0\0\x20' and len(wire.read(32)) == 32, 'wrong challenge')
                    conn.sendall(len(offer).to_bytes(4, 'big') + offer)
                    # Keep the peer write side and prompt input open. A refusal cannot be credited to their EOF.
                    require(wire.read(1) == b'', 'client sent more bytes after rejected offer')
                status = proc.wait(timeout=15)
                require(status == 1 and proc.stdout.read() == b'' and
                        proc.stderr.read().strip() == b'nitro-client: request failed', 'unexpected client outcome')
            finally:
                if proc.poll() is None:
                    proc.kill()
    return dict(challenge_frame_bytes=36, additional_client_bytes=0, stdout_bytes=0,
                client_exit=status, offer_sha256=hashlib.sha256(offer).hexdigest())


def replay():
    trace = json.loads(CAPTURE.read_bytes())['capture']
    streams = []
    for address, entry in enumerate(trace['stream_audit']):
        require(entry['worker'] == address, 'unexpected worker address')
        frames = [base64.b64decode(f, validate=True) for f in entry['frames_base64']]
        challenge = bytes.fromhex(entry['challenge_hex'])
        receipt, = [bytes.fromhex(row['receipt_hex']) for row in trace['public_log']
                    if row['op'] == 'receive' and row['worker'] == address]
        require(len(frames) == 5, 'wrong phase count')
        client = challenge + frames[1] + frames[3] + receipt
        service = frames[0] + frames[2] + frames[4]
        require(hashlib.sha256(client).hexdigest() == entry['client_stream_sha256'] and
                hashlib.sha256(service).hexdigest() == entry['service_stream_sha256'], 'different TCP stream')
        widths = padded.check_frames(challenge + b''.join(frames) + receipt, challenge[4:], frames[0][4:])
        streams.append(dict(worker=address, client_sha256=entry['client_stream_sha256'],
                            service_sha256=entry['service_stream_sha256'], payload_bytes=widths))
    require(len(streams) == 2, 'expected both live fixture streams')
    return streams


def check(client, eif, policy_output):
    e = json.loads((HERE / 'evidence.json').read_bytes())
    arm = ROOT / 'proof/padded-arm64/evidence.json'
    require(digest(client) == json.loads(arm.read_bytes())['artifacts']['nitro-client']['sha256'], 'wrong selected client')
    require(eif.stat().st_size == e['file']['bytes'] and digest(eif) == e['file']['sha256'], 'wrong EIF')
    payload = e['checked_payload_and_bootstrap']
    manifest_file = HERE / 'deployment.json'
    require(digest(manifest_file) == payload['customer_ramdisk_files']['rootfs/deployment.json']['sha256'], 'wrong manifest')
    manifest = json.loads(manifest_file.read_bytes())
    pcrs = payload['measurements']
    cli = e['nitro_cli']['description']
    require(cli['CheckCRC'] is True and cli['IsSigned'] is False and
            cli['Measurements'] == {'HashAlgorithm': 'Sha512_48 { .. }', **pcrs}, 'different CLI or reconstructed PCRs')
    qemu = shutil.which('qemu-aarch64')
    require(qemu, 'qemu-aarch64 required')
    with tempfile.TemporaryDirectory() as tmp:
        measurements = Path(tmp) / 'measurements.json'
        # The EIF byte checker independently reproduces SHA-384 PCRs. Normalize only the
        # algorithm label to the spelling accepted by the existing policy packager.
        measurements.write_text(json.dumps({'Measurements': {'HashAlgorithm': 'Sha384', **pcrs}}))
        policy = Path(tmp) / 'client-policy.json'
        subprocess.run([sys.executable, PACKAGE, 'policy', manifest_file, measurements, policy], check=True)
        raw = policy.read_bytes()
        require(packaged_policy.matches(raw, manifest, pcrs), 'noncanonical generated policy')
        require(not packaged_policy.matches(raw, manifest, dict(pcrs, PCR0='12'*48)), 'wrong PCR accepted')
        require(not packaged_policy.matches(raw + b'\n', manifest, pcrs), 'noncanonical whitespace accepted')
        if policy_output:
            with policy_output.open('xb') as output:
                output.write(raw)
        else:
            require((HERE/'client-policy.json').read_bytes() == raw, 'checked-in policy differs')
        sample = SAMPLE.read_bytes()
        prefix = b'ZTO1' + bytes.fromhex('09'+'00'*31)
        for key in ['executable_sha256', 'model_sha256', 'tokenizer_sha256']:
            prefix += bytes.fromhex(manifest[key])
        suffix = b''.join(n.to_bytes(4, 'big') for n in padded.LIMITS) + len(sample).to_bytes(4, 'big') + sample
        offered = prefix + padded.CONFIGURATION + suffix
        padded.check_identity(raw, offered)
        refused = {'unbound_historical_aws_document': reject(qemu, client, policy, offered),
                   'stock_domain_same_document': reject(qemu, client, policy, prefix + bytes.fromhex('8a97e07106ba1940c73ef83196df2fd46027ad21de00b7ccf4154c243ef39075') + suffix)}
    inputs = [Path(__file__).resolve(), manifest_file, HERE/'evidence.json', arm, PACKAGE, SAMPLE, CAPTURE,
              ROOT/'tee/release/gate.py', ROOT/'tee/release/packaged_policy.py', ROOT/'tee/release/padded_qualification.py']
    return dict(profile='padded-v1', policy_bytes=len(raw), policy_sha256=hashlib.sha256(raw).hexdigest(),
                pcrs=pcrs, client_sha256=digest(client), eif=e['file'], rejected=refused, local_socket_streams=replay(),
                qemu_version=subprocess.check_output([qemu, '--version'], text=True).splitlines()[0],
                qemu_sha256=digest(Path(qemu)), inputs_sha256={str(p.relative_to(ROOT)):digest(p) for p in inputs})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--client', type=Path, default=ROOT/'target/padded-arm64/nitro-client')
    parser.add_argument('--eif', type=Path, default=ROOT/'target/padded-arm64-eif/service.eif')
    parser.add_argument('--write-policy', type=Path, help='write a new policy file instead of comparing the checked-in copy')
    args = parser.parse_args()
    print(json.dumps(check(args.client, args.eif, args.write_policy), indent=2, sort_keys=True))
