# Padded ARM64 development image on Linux 6.6.79

The hardware boot test of the first successor image found a missing mount point and an unsupported hardening syscall. This image supplies empty guest mount directories and uses the matched kernel, init and NSM driver in the AWS Nitro bootstrap v6.6.79 ARM64 release. It retains the reproduced service, original model and tokenizer selection. [Earlier hardware observations](../padded-successor-eif/README.md) · [AWS boot release](https://github.com/aws/aws-nitro-enclaves-sdk-bootstrap/releases/tag/v6.6.79)

From the repository root, restore the service and prepare the BF16 file as described in the earlier image instructions. Download the published boot bundle and check its archive SHA-256 before extracting its ARM64 files. The recipe uses the AWS EIF builder source at commit `5bf1c75115160429a9e1a7575336f77e5808c79a`, Python 3.11 and Nitro CLI. Use an unused working directory for the following commands.

```sh
work=$(mktemp -d)
curl -fL https://github.com/aws/aws-nitro-enclaves-sdk-bootstrap/releases/download/v6.6.79/enclaves-blobs.txz -o "$work/enclaves-blobs.txz"
echo "179af075ea9fa33cd6dcbe08e32f716e082ec392cdda599b8904bc0f0ff8bf25  $work/enclaves-blobs.txz" | sha256sum -c -
tar -xJf "$work/enclaves-blobs.txz" -C "$work"
git clone https://github.com/aws/aws-nitro-enclaves-image-format "$work/format"
git -C "$work/format" checkout --detach 5bf1c75115160429a9e1a7575336f77e5808c79a
cargo +1.100.0 build --manifest-path "$work/format/eif_build/Cargo.toml"
python3.11 proof/padded-successor-nitro/build.py "$work/format/target/debug/eif_build" "$work/enclaves-blobs/build-ARM64/aarch64" target/padded-cancellation-successor/nitro-service .tools/qwen3/weights.bf16 "$work/service.eif" > "$work/measurements.json"
cmp "$work/measurements.json" proof/padded-successor-nitro/evidence.json
```

The verifier checks the kernel and command line, parses both CPIO archives, hashes each selected payload and independently recomputes PCR0–PCR2 for comparison with Nitro CLI. The unsigned image has a separate development identity. Release selection and an independently trusted observation remain operator decisions.

## Non-debug development session

The retained ARM64 client asked the public question “What is 2 + 2?” with a limit of eight tokens and received `2 + 2 = 4.`. The client exited with status zero. The relay checked all seven public frames, the SHA-256 receipt for the returned ciphertext, the expected client output and the client-side EOF. Application-level receipt acceptance at the service and the client's plaintext output are distinct observations. The parent ran both the client and the relay for this development check. [Session observation](session.json) · [Public frames](public-frames.bin) · [Client policy](policy.json)

| Payload | Bytes |
| --- | ---: |
| Challenge | 32 |
| Attested offer | 4,669 |
| First and second Noise flights | 48 each |
| Encrypted request | 16,421 |
| Encrypted response | 61,470 |
| Forwarded receipt | 32 |

Each frame has an additional four-byte length header. The full stream is 82,748 bytes. The results describe one observed run of this image and client. They supply no measured frequency for interruption, private-input-dependent emission, timing, entropy failure, or a particular public observer decision. [Session collector](../padded-client-successor/dev_session.py) · [All-tape dispatch bound](../padded-dynamic-dispatch-population/README.md)

Two builds with the AWS EIF builder yielded the same 1,225,891,761 bytes and measurement receipt. The separate packaged-offer verifier accepted the archived AWS-signed offer at its observed time, 20:32:31 UTC. Across the eleven whole seconds of the host run it accepted 20:32:28 through 20:32:36 and rejected 20:32:26 and 20:32:27. The leaf certificate's validity began at 20:32:28. [Measurements](evidence.json) · [Verifier result](offer-replay.json)

To verify the captured session from a checkout, use the independently selected packaged-offer verifier for your platform and its expected SHA-256. The native ARM64 verifier used for this receipt was `fcf7f54e8d095c26fc060393f8eff400fa16da10bd32bc46e27d46b6b46cf817`. The replay checks the time-dependent results, challenge, configuration, responder key, policy, measured deployment, frame widths and ciphertext receipt. The local plaintext and process results come from the session collector. [Packaged verifier build](../padded-packaged-offer/README.md)

```sh
python3.11 -B proof/padded-successor-nitro/replay.py "$VERIFIER" "$EXPECTED_VERIFIER_SHA256"
```

## Session with returned socket calls

A second non-debug run recorded the parent relay's returned TCP and VSOCK data calls for the same public case and measured image. The client's 16,421-byte request and the service's 61,470-byte response are payload lengths. Each wire frame also carries its four-byte header. [Public frames and session result](returned-session/summary.json) · [Returned calls](returned-session/socket-returns.json)

The relay read the clock after it had the complete offer and before it forwarded the offer to the client. It read the clock again after receiving the client's first complete Noise flight. Both readings fell in Unix second 1796157418. Under the host clock assumptions, these observations bracket the client's attestation decision. The packaged verifier accepts the captured offer at every whole second in that interval. Run the replay with the independently selected verifier and its digest. [Clock-window proof and assumptions](../attestation-clock-window/README.md) · [Offer replay](returned-session/offer-replay.json)

```sh
python3.11 -B proof/padded-successor-nitro/replay.py --returned-session "$VERIFIER" "$EXPECTED_VERIFIER_SHA256"
```

The offline socket replay reconstructs 22 returned calls, including the client's final TCP EOF. Each of the seven phases had one header receive, one payload receive and one framed send in this run. The replay checks each socket, demand, returned prefix, monotonic bracket and byte commitment. Run `python3.11 -B proof/padded-successor-nitro/replay_returns.py --full` to see each call's position within its frame and stream. Seven controls exercise changes to the transcript and its call boundaries. [Socket replay receipt](returned-session/returns-replay.json) · [Formal correspondence to V2 public frames](RETURNED-PREFIX.md)
