"""Replay the same ordinary socket-return words into both compiled consumers."""
from hashlib import sha256
from pathlib import Path
import random
import subprocess
import sys


def require(condition, description):
    if not condition:
        raise ValueError(description)


def signature(word):
    return "/".join(item.hex() if item else "eof" for item in word)


def stopped(first, parts, policy, trigger):
    seen = [first]
    for part in parts:
        if decision(seen, policy, trigger):
            break
        seen.append(part)
    return seen


def decision(seen, policy, trigger):
    return (policy == "prior" or (policy == "one_read" and len(seen) >= 2) or
            (policy == "byte" and len(seen) == 3 and seen[-1][:1] == bytes([trigger])))


def expected(first, second, payload):
    from collections import Counter
    counts = [int(r.split("/")[1]) for r in payload.split()[2].split(",")]
    by_policy = Counter()
    output = []
    for model, index in (("exact", None), ("fifth", 4), ("last", 51)):
        reference = bytearray(second)
        if index is not None:
            reference[index] ^= 1
        for take in range(len(counts)+1):
            native, simulated = [], []
            offset = 0
            for n in counts[:take]:
                native.append(second[offset:offset+n])
                simulated.append(bytes(reference[offset:offset+n]))
                offset += n
            for policy in ("run", "prior", "one_read", "byte"):
                a = stopped(first, native, policy, second[4])
                b = stopped(first, simulated, policy, second[4])
                mismatch = next((i for i, x in enumerate(a[1:]) if x != simulated[i]), -1)
                visible = b"".join(a[1:])
                require((mismatch < 0) == reference.startswith(visible), "first exposed mismatch differs")
                if take == len(counts):
                    by_policy[model+"/"+policy] += int(mismatch >= 0)
                output.append(f"{model} {take} {policy} {mismatch} {signature(a)} {signature(b)} {int(decision(b,policy,second[4]))}")
    return output, by_policy


def native(root, work, images, tools, parent, source, runner):
    sys.path.insert(0, str(root/"proof/native-partial-handshake-stop"))
    sys.path.insert(0, str(root/"proof/model-decoder"))
    from guest import socket_run
    from second_flight_ingress_vectors import BASE, NAME, digest, exchange, fixtures, flight, hkdf, invoke
    from collections import Counter
    rng = random.Random(20261128252)
    secret, static, remote_secret, binding = (rng.randbytes(32) for _ in range(4))
    remote = exchange(static, BASE)
    ck, h, first = flight(NAME, digest(digest(NAME+binding)+remote), secret, remote)
    ck, _, second = flight(ck, h, remote_secret, exchange(secret, BASE))
    tx, rx = hkdf(ck, b"")
    service_images = {n: images[n] for n in ("original","framed")}
    hashes = {n: sha256(p.read_bytes()).hexdigest() for n,p in images.items()}
    guest, responders = fixtures(images["client"], service_images, work, tools["clang"], tools["lld"], hashes)
    require(sha256(guest.read_bytes()).hexdigest() == parent["cuts"]["runner_sha256"], "different native client runner")
    marker = bytes([0,0,0,48])
    profiles = {}
    for cpu in ("max","cortex-a53"):
        for name, service in responders.items():
            reply = invoke(tools["qemu"], cpu, service, static+remote+binding+remote_secret+first)
            require(reply == b"\x01"+second+rx+tx, "different native second flight from "+name)
        first_frame, second_frame = marker+first, marker+second
        for which, wire in (("first",first_frame),("second",second_frame)):
            require(sha256(wire).hexdigest() == parent["cuts"][which+"_frame_sha256"], "different wire")
        payloads = []
        source_expected, predicted = [], []
        costs = Counter()
        for cut in range(53):
            sample, outcome = socket_run(tools["qemu"], cpu, guest, secret+remote+binding,
                                         first_frame, second_frame, tx+rx, cut)
            lines, charge = expected(first_frame,second_frame,sample)
            payloads.append(sample)
            source_expected.append(outcome)
            predicted.extend(lines)
            costs.update(charge)
        stdin = "\n".join(payloads)+"\n"
        for exe, answers in ((source,source_expected),(runner,predicted)):
            result = subprocess.run([exe], input=stdin, text=True, capture_output=True, timeout=90)
            require(result.returncode==0 and result.stdout.splitlines()==answers,
                    f"different {Path(exe).name} output on {cpu}: "+result.stderr[-600:])
        require(costs["last/run"]==1 and costs["fifth/run"]==48 and costs["fifth/prior"]==0
                and costs["last/one_read"]==0, "unexpected stopped byte costs")
        profiles[cpu] = {"proper_eof_offsets":52, "complete_controls":1, "participating_responders":sorted(responders),
                         "same_syscall_word_sha256":sha256(stdin.encode()).hexdigest(),
                         "observation_comparisons":len(predicted), "unit_weight_final_errors":dict(costs),
                         "retained_first_frame_sha256":sha256(first_frame).hexdigest(),
                         "source_after_eof_calls":parent["cuts"]["profiles"][cpu]["after_EOF_addressed_calls"]}
    return profiles


if __name__ == "__main__":
    import json
    opts=json.load(sys.stdin)
    root=Path(opts["root"])
    # This predecessor loads its native ELF checker under the name "check".
    # Run it in a fresh interpreter, independently of the proof staging code.
    sys.path.insert(0,str(root/"proof/native-wipe"))
    import check
    require(Path(check.__file__).resolve()==root/"proof/native-wipe/check.py","different native ELF loader")
    output=native(root,Path(opts["work"]),{k:Path(v) for k,v in opts["images"].items()},
                  {k:Path(v) for k,v in opts["tools"].items()},opts["parent"],
                  Path(opts["source"]),Path(opts["runner"]))
    print(json.dumps(output,sort_keys=True))
