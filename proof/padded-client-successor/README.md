# Retained unsigned padded ARM64 host client

The retained candidate is a static ARM64 Linux executable of 5,482,968 bytes with SHA-256 `93b738ff78d732609904265deba883e236b424f37d91d3405539d3a8df202780`. The historical client selected by the earlier x86-host build was 5,144,704 bytes with SHA-256 `e7cbdda0e9e49b1ea69fc3870120a805c5a7724cf0a953dd77f206f9fef10882`. Both use the same pinned padded protocol overlay. Operator approval, measured image selection and a successful witnessed attestation remain separate release steps. [Historical build receipt](../padded-arm64/evidence.json) · [Release evidence](../../assurance/RELEASE-EVIDENCE.md)

## Restore and replay

From a fresh checkout, restore to a new path in an existing directory. Python 3 with XZ support checks the compressed SHA-256, decoded byte count and full ELF digest. On native AArch64 Linux, exercise the restored binary with a synthetic local policy and a loopback peer.

```sh
python3 -B proof/padded-client-successor/restore.py /tmp/nitro-client-successor
python3 -B proof/padded-client-successor/validate.py /tmp/nitro-client-successor > /tmp/client-successor-runtime.json
cmp /tmp/client-successor-runtime.json proof/padded-client-successor/runtime-evidence.json
```

The original fixture observes the 4-byte length and 32-byte client challenge, then half-closes the peer while keeping client stdin open and empty. It requires EOF with zero additional client bytes, empty stdout, exit code 1 and the diagnostic `nitro-client: request failed`. The validator pins the original function and policy input and launches the ELF directly. This exercises refusal before attestation. [Original fixture](../padded-arm64/smoke.py) · [Observed result](runtime-evidence.json)

## Reproduce the native source build

The build used Amazon Linux 2023 AArch64, GCC 11.5.0, GNU binutils 2.41, kernel6.18-headers 6.18.62-127.181, Perl 5.32.1, and Rust 1.100.0 with the ARM64 musl target installed. The Cargo registry must include the locked packages, including vendored OpenSSL from `openssl-src 300.6.1+3.6.3`. Use the Verus source checkout at `078b7dde7f484c78bfc7b66a70f28ba171e6d3dd`. The historical checks pin the request overlay, staged protocol, lockfile and transitive session proof inputs. The compiler uses Debian musl headers and the Rust target’s bundled musl runtime. [Native tool and source hashes](build-evidence.json) · [Staging recipe](rebuild.py)

The vendored OpenSSL build embeds its configured module path, so the native build uses the literal scratch path below. Use an environment you control and an unused `/tmp/fv-client-successor/canonical`. On the qualified host, stage the public musl headers and Perl build modules under that directory’s parent. The following commands use the Amazon Linux DNF download plugin, RPM extraction tools and Debian’s original ARM64 musl development package.

```sh
base=/tmp/fv-client-successor
mkdir -p "$base"/{headers,perl-root,perl-rpms}
curl -fL 'https://deb.debian.org/debian/pool/main/m/musl/musl-dev_1.2.5-3.1~deb13u1_arm64.deb' -o "$base/musl-dev.deb"
(cd "$base" && echo '384ea029e3694baac696d3993d93246f9a4b3741c493697e1ceb7256d8820748  musl-dev.deb' | sha256sum -c - && ar p musl-dev.deb data.tar.xz | tar -xJ -C headers)
dnf -q download --resolve --destdir "$base/perl-rpms" perl-core
(cd "$base/perl-root" && for pkg in ../perl-rpms/perl-*.rpm; do rpm2cpio "$pkg" | cpio -idm --quiet './usr/share/perl5/*' './usr/lib64/perl5/*'; done)
python3 -B proof/padded-client-successor/rebuild.py /path/to/verus-source > /tmp/client-successor-build.json
cmp /tmp/client-successor-build.json proof/padded-client-successor/build-evidence.json
```

The source recipe uses `cargo build --locked --offline`, checks the output against the retained client, and verifies AArch64 ELF headers, absence of an interpreter and absence of a dynamic section. Two independent empty-target builds produced identical bytes, and the packaged recipe reproduced the binary again. The retained archive supports native refusal replay independently of compiler, Perl, Cargo and package mirror availability.

## Exercise an already running development enclave

On the ARM64 parent host, supply the unsigned successor client, the deployment manifest embedded in the development EIF, and that EIF’s nonzero PCR0–2. The measurement file can be a plain PCR map, a Nitro CLI object with a `Measurements` map, or a build receipt with `verification.measurements`. Use the current enclave CID and a new local output directory.

```sh
python3 -B proof/padded-client-successor/dev_session.py \
  --cid "$ENCLAVE_CID" --client /tmp/nitro-client-successor \
  --manifest proof/padded-successor-eif/deployment.json \
  --measurements /path/to/development-measurements.json \
  --output /tmp/unsigned-padded-session
```

The checker verifies the native client digest, sends the repository’s fixed arithmetic prompt through a child-owned loopback connection, and forwards frames to the running guest on VSOCK port 5000. The client applies its normal attestation checks. A completed run requires the expected answer, exit status zero, all seven padded frames and a forwarded receipt equal to the SHA-256 of the observed response ciphertext. The transport observation ends at receipt forwarding. Server acceptance requires separate guest evidence. The local directory retains the policy, complete observed frames, client diagnostic and a phase summary, including the last stage reached on failure. [Checker](dev_session.py) · [Padded frame checks](../../tee/release/padded_qualification.py)

Add `--trace-returns` to the development session command to record the relay’s returned socket calls in `socket-returns.json`. Each row contains the leg (`client_loopback` for TCP or `guest_vsock` for VSOCK), method, requested byte count, returned byte count, and the local monotonic nanosecond readings before and after the call. The final TCP EOF read has demand 1 and return count 0. The collector writes the trace after the reference answer and EOF checks. A VSOCK send return measures local socket acceptance. Guest receipt consumption needs its own evidence.

The trace commits to the exact slices of the seven length-prefixed frames in `public-frames.bin`. Its SHA-256 starts with the ASCII bytes of `fv-zdr/development-tcp-vsock-returns/v1` followed by NUL. Each call appends a big-endian `>BIIQQ` record (tag, demand, returned count, before, after), then the bytes read or accepted. Tags 0 through 3 respectively identify TCP receive, TCP send, VSOCK receive and VSOCK send. Each complete frame is received as header and payload before being sent, with partial returns retained. The session summary brackets client verification using two host Unix seconds. It records `offer_observed_at` before sending the offer to the client and `first_flight_observed_at` after reading the client’s complete first flight.
