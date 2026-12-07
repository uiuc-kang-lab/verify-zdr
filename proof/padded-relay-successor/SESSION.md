# Native relay development session

The unmodified ARM64 relay forwarded the retained client's public request to a non-debug Linux 6.6.79 enclave on port 5000. The client returned `2 + 2 = 4.`. Both client and relay exited with status zero. This run exercised their ordinary executable entry points. The separate instrumented run provides the individual returned calls. [Direct session result](session-evidence.json) · [Instrumented run](../padded-successor-nitro/README.md)

The `image` and `policy_sha256` fields identify the reference used to construct the client policy. The test launched the matching EIF and supplied its running CID to the session checker. The checker verifies that the CID denotes a running non-debug enclave, snapshots the two selected executables, confirms the relay owns its loopback listening socket and runs the client against it. The client performs the attestation and PCR checks. The observer ran on the enclave parent.

For an already running development instance of the [measured image](../padded-successor-nitro/evidence.json), supply its CID and the restored client and relay paths.

```sh
python3.11 -B proof/padded-relay-successor/session.py "$CID" "$CLIENT" "$RELAY" 119e961aa340f839d66303a82c2fadfd3045f4a99b06589296f601c040dcd164
```

The CID is assigned per launch. The committed observation records the value used in this run. [Session checker](session.py)
