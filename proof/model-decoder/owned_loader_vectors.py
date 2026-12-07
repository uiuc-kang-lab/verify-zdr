#!/usr/bin/env python3
"""Exercise the original A64 owned-loader entries with independent file and SHA-256 oracles.

The runner preserves and rechecks every production PT_LOAD byte. The fixture
supplies real file descriptors and observes the returned Rust variants. QEMU
system calls and finite vectors supply runtime evidence for the two ELF images.
"""

import argparse
import contextlib
import hashlib
import json
import os
import re
import struct
import subprocess
import tempfile
import threading
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from embedding_vectors import build_linked_runner

LAYOUT = {
    "public_load": {
        "symbol": "_RINvNtCsesMwPgq1z2L_12confined_tee9artifacts25authenticate_private_copyNtNtCs3Eu4W0LhSih_3std2fs4FileECsgMkMwc8WcH2_13nitro_service",
        "pc": "0xb07780",
        "bytes": 236,
        "sha256": "ae903c2c2a468b125996ecc2c1b1e74fc90aa5c2bebefd2ed646c8e8cd356ffb",
    },
    "internal_load": {
        "symbol": "_RINvNtCsbx7qpnpzxB3_17confined_boundary15artifact_loader4loadINtNtCsesMwPgq1z2L_12confined_tee9artifacts12NativeReaderNtNtCs3Eu4W0LhSih_3std2fs4FileEECsgMkMwc8WcH2_13nitro_service",
        "pc": "0xb0ba00",
        "bytes": 1148,
        "sha256": "404254e4d04a8f6d48eba6da723fc343fc2908a2be03f6183a440e648f2fed37",
    },
    "libc_start_main": {
        "symbol": "__libc_start_main",
        "pc": "0xb8643c",
        "bytes": 84,
        "sha256": "f955c254991fa6f809ba74a20806c48398f15d3be43c077966ef94ff72f8cb17",
    },
}
MODEL_RECORD = ROOT / "assurance/evidence/encrypted-model-linux-2026-11-28.json"
U64_MAX = 2**64 - 1
ENTRY = {"public": 0, "internal": 1}
HEADER = struct.Struct("<5Q32s")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def reads(trace, fd):
    """Original Linux read sizes, return lengths and errno values observed by QEMU."""
    pattern = rf"^\d+ read\({fd},0x[0-9a-f]+,(\d+)\) = (-?\d+)(?: errno=(\d+))?"
    return [
        [int(n), int(ret), int(error or 0)]
        for n, ret, error in re.findall(pattern, trace, re.MULTILINE)
    ]


def packet(entry, fd, declared, maximum, digest, flags=0):
    return HEADER.pack(ENTRY[entry], fd & U64_MAX, declared, maximum, flags, digest)


def check_success(header, size, digest):
    require(len(header) == 56, "missing native success header")
    ok, capacity, length = struct.unpack_from("<3Q", header)
    require(
        len(header) == 56 and (ok, length) == (0, size) and capacity >= size,
        "incorrect owned length or capacity",
    )
    require(
        header[24:] == digest,
        "original returned digest differs from independent SHA-256",
    )


def observe(
    command,
    entry,
    fd,
    declared,
    maximum,
    digest,
    expected,
    *,
    tags=None,
    overwrite=False,
    source=None,
):
    if source is not None:
        source.seek(0)
    completed = subprocess.run(
        command,
        input=packet(entry, fd, declared, maximum, digest, overwrite),
        pass_fds=(fd,) if fd >= 0 else (),
        check=False,
        capture_output=True,
        timeout=30,
    )
    trace = completed.stderr.decode()
    require(completed.returncode == 0, "native loader fixture failed: " + trace[-1200:])
    if tags is None:
        check_success(completed.stdout[:56], len(expected), digest)
        require(
            completed.stdout[56:] == expected,
            "private copy differs from all expected input bytes",
        )
        if overwrite:
            require(
                expected[0] != 0x5A and os.pread(fd, 1, 0) == b"Z",
                "host source change was not observed",
            )
    else:
        require(
            len(completed.stdout) == 32, "failed loader exposed unexpected output bytes"
        )
        sentinel, tag, n, bound = struct.unpack("<4Q", completed.stdout)
        require(
            (sentinel, tag) == (U64_MAX, tags[entry]),
            f"wrong native failure tag: {entry} {tag}",
        )
        if tag == 1:
            require(
                (n, bound) == (declared, min(2**63 - 1, maximum)),
                "wrong reported upper bound",
            )
    return reads(trace, fd)


@contextlib.contextmanager
def deadline(process, seconds):
    timer = threading.Timer(seconds, process.kill)
    timer.start()
    try:
        yield
    except BaseException:
        process.kill()
        raise
    finally:
        timer.cancel()


def controlled_pipe(
    command, entry, payload, digest, expected, deliver, interrupt=False
):
    """Release source bytes only after observing specified real guest read returns.

    Each delivery key counts completed reads. A missing key leaves the pipe
    unchanged, and None closes it so the trailing-byte probe observes EOF.
    """
    r, w = os.pipe()
    with (
        os.fdopen(r, "rb", buffering=0) as receiver,
        os.fdopen(w, "wb", buffering=0) as sender,
    ):

        def advance(completed):
            if completed not in deliver:
                return
            data = deliver[completed]
            if data is None:
                sender.close()
            else:
                require(sender.write(data) == len(data), "short pipe fragment")

        with (
            subprocess.Popen(
                command,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                pass_fds=(r,),
            ) as child,
            deadline(child, 30),
        ):
            child.stdin.write(
                packet(
                    entry, r, len(payload), len(payload), digest, 2 if interrupt else 0
                )
            )
            child.stdin.close()
            advance(0)
            trace = []
            for line in child.stderr:
                for read in reads(line.decode(), receiver.fileno()):
                    trace.append(read)
                    require(
                        trace == expected[: len(trace)],
                        f"unexpected real pipe read: {trace}",
                    )
                    advance(len(trace))
            output = child.stdout.read()
            require(
                child.wait() == 0 and trace == expected,
                f"native pipe reads did not complete: {trace}",
            )
        check_success(output[:56], len(payload), digest)
        require(output[56:] == payload, "returned pipe bytes differ")
    return trace


def small_vectors(command):
    counts = {e: 0 for e in ENTRY}
    traces = {}

    def seq(n):
        return bytes((13 + 97 * i) & 255 for i in range(n))

    with tempfile.TemporaryFile() as src:
        for entry in ENTRY:

            def case(
                name,
                fd,
                declared,
                maximum,
                digest,
                expected,
                wanted,
                *,
                entry=entry,
                **kwargs,
            ):
                got = observe(
                    command, entry, fd, declared, maximum, digest, expected, **kwargs
                )
                require(
                    got == wanted,
                    f"wrong original file reads for {entry}/{name}: {got}",
                )
                traces[entry + "/" + name] = got
                counts[entry] += 1

            for size in (1, 3, 31, 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 4097):
                payload = seq(size)
                src.seek(0)
                src.truncate()
                src.write(payload)
                src.flush()
                case(
                    f"accept-{size}",
                    src.fileno(),
                    size,
                    size,
                    hashlib.sha256(payload).digest(),
                    payload,
                    [[size, size, 0], [1, 0, 0]],
                    overwrite=True,
                    source=src,
                )

            payload = seq(97)
            src.seek(0)
            src.truncate()
            src.write(payload)
            src.flush()
            digest = hashlib.sha256(payload).digest()
            for byte in range(32):
                wrong = bytearray(digest)
                wrong[byte] ^= 1 << (byte % 8)
                case(
                    f"wrong-digest-{byte}",
                    src.fileno(),
                    97,
                    97,
                    wrong,
                    None,
                    [[97, 97, 0], [1, 0, 0]],
                    tags={"public": 5, "internal": 6},
                    source=src,
                )

            case(
                "empty", -1, 0, 50, digest, None, [], tags={"public": 0, "internal": 0}
            )
            case(
                "oversize",
                -1,
                51,
                50,
                digest,
                None,
                [],
                tags={"public": 1, "internal": 1},
            )
            case(
                "isize-overflow",
                -1,
                U64_MAX,
                U64_MAX,
                digest,
                None,
                [],
                tags={"public": 1, "internal": 1},
            )
            case(
                "early-eof",
                src.fileno(),
                100,
                100,
                digest,
                None,
                [[100, 97, 0], [3, 0, 0]],
                tags={"public": 2, "internal": 2},
                source=src,
            )
            case(
                "trailing",
                src.fileno(),
                96,
                100,
                digest,
                None,
                [[96, 96, 0], [1, 1, 0]],
                tags={"public": 3, "internal": 3},
                source=src,
            )

            # An open, nonblocking pipe reports EAGAIN either before the first
            # byte or specifically on the separate final EOF probe.
            for probe in (False, True):
                r, w = os.pipe2(os.O_NONBLOCK)
                try:
                    if probe:
                        os.write(w, payload)
                    case(
                        "probe-io-error" if probe else "read-io-error",
                        r,
                        97,
                        97,
                        digest,
                        None,
                        [[97, 97, 0], [1, -1, 11]] if probe else [[97, -1, 11]],
                        tags={"public": 4, "internal": 5 if probe else 4},
                    )
                finally:
                    os.close(w)
                    os.close(r)

            # The next fragment is released only after observing the preceding
            # real read return. This also works on hosts with socket restrictions.
            fragments = [
                payload[:1],
                payload[1:8],
                payload[8:10],
                payload[10:29],
                payload[29:32],
                payload[32:],
            ]
            wanted = []
            left = len(payload)
            for fragment in fragments:
                wanted.append([left, len(fragment), 0])
                left -= len(fragment)
            wanted.append([1, 0, 0])
            schedule = dict(enumerate([*fragments, None]))
            traces[entry + "/fragmented"] = controlled_pipe(
                command, entry, payload, digest, wanted, schedule
            )
            counts[entry] += 1
            for stage in ("read", "probe"):
                # A guest SIGALRM delivered without SA_RESTART produces EINTR
                # in the genuine libc read. Both the data and probe loops retry.
                if stage == "read":
                    expected = [[97, -1, 4], [97, 97, 0], [1, 0, 0]]
                    deliver = {1: payload, 2: None}
                else:
                    expected = [[97, 97, 0], [1, -1, 4], [1, 0, 0]]
                    deliver = {0: payload, 2: None}
                traces[entry + "/" + stage + "-interrupted"] = controlled_pipe(
                    command, entry, payload, digest, expected, deliver, True
                )
                counts[entry] += 1
    return counts, traces


def model_vector(command, model):
    record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    size = record["bytes"]
    digest = bytes.fromhex(record["sha256"])
    compared = hashlib.sha256()
    with model.open("rb") as source, tempfile.TemporaryFile() as log:
        fd = source.fileno()
        require(os.fstat(fd).st_size == size, "wrong packed Qwen3 deployment length")
        with (
            subprocess.Popen(
                command,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=log,
                pass_fds=(fd,),
            ) as native,
            deadline(native, 300),
        ):
            native.stdin.write(packet("public", fd, size, size, digest))
            native.stdin.close()
            check_success(native.stdout.read(56), size, digest)
            offset = 0
            while offset < size:
                n = min(1024 * 1024, size - offset)
                buf = native.stdout.read(n)
                require(
                    len(buf) == n and buf == os.pread(fd, n, offset),
                    f"model bytes differ at offset {offset}",
                )
                compared.update(buf)
                offset += n
            require(
                native.stdout.read(1) == b"" and native.wait(timeout=30) == 0,
                "native model return failed",
            )
        require(
            compared.digest() == digest,
            "returned bytes differ from the approved model SHA-256",
        )
        log.seek(0)
        observed = reads(log.read().decode(), fd)
        require(
            observed[-1] == [1, 0, 0]
            and all(0 < r <= n and e == 0 for n, r, e in observed[:-1])
            and sum(r for _, r, _ in observed[:-1]) == size,
            "incomplete approved model read trace",
        )
    return {
        "entry": "public",
        "byte_compared": size,
        "returned_sha256": compared.hexdigest(),
        "source_reads": observed,
    }


def run(elf, clang, lld, qemu, weights):
    image = elf.read_bytes()
    digest = hashlib.sha256(image).hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    require(
        struct.unpack_from("<Q", image, 32)[0] == 64
        and struct.unpack_from("<HH", image, 54) == (56, 9),
        "unexpected original PHDR geometry",
    )
    with tempfile.TemporaryDirectory() as scratch:
        runner = build_linked_runner(
            elf,
            Path(scratch),
            clang,
            lld,
            LAYOUT,
            (HERE / "owned_loader_fixture.S").read_text(),
            digest,
        )
        command = [qemu, "-strace", "-cpu", "max", str(runner)]
        counted, traces = small_vectors(command)
        out = {
            "elf_sha256": digest,
            "cpu": "max",
            "small_cases": counted,
            "source_reads": traces,
        }
        if weights:
            out["approved_packed_model"] = model_vector(command, weights)
        return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path, nargs="+")
    parser.add_argument(
        "--weights",
        type=Path,
        help="exercise the exact approved full packed Qwen3 weights",
    )
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(
        json.dumps(
            [run(f, args.clang, args.lld, args.qemu, args.weights) for f in args.elf],
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
