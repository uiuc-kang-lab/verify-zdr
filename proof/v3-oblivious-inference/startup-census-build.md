# Build and verify the guest startup census

The diagnostic uses the normal service EIF, framed client and client policy. A separate guest image contains the Rust census coordinator and a static helper for tracing a single child. The coordinator accepts a 32-byte public challenge and one of two public fixture selectors on guest port 5122. The fixture selects 65 bytes embedded in the guest measurement. The client receives the normal genuine-role environment, an already published input pipe and a separate frame-output descriptor. The helper stops the client at entry to the first recognized input read and reaps it. [Guest coordinator and verifier](../../tee/nitro/examples/preauth-census.rs) · [Measured components](startup-census-fixture/guest-image.json)

The sealed report binds the selector, relying party's challenge, helper census and the exact service challenge and signed offer. A complete report requires a successful helper exit, an initial successful exec, a terminal input-read syscall entry and a completed service-offer relay. The verifier checks the expected nonzero PCRs, AWS signature and observation time. The independent host replay additionally verifies the signed service offer against the framed client's enrolled policy. An incomplete result has its own authenticated status. The diagnostic covers one traced process through the identified read entry, in a guest with its own measurement and scheduling. It records syscall numbers, descriptor classes and outcome classes. It supplies neither user-mode instruction counts nor a deployment timing distribution. [Host replay](startup_census.py)

For offline reproduction, use the source revision associated with the enrollment, the repository’s pinned proof container and GNU release toolchain. The same command builds the static helper with the Rust guest’s pinned OpenSSL archive. The builder mounts the checkout at the canonical source path and uses `/build/target` for Cargo output. Point the following commands at local copies of the enrolled service, client, balanced gate and policy.

```bash
p=proof/v3-oblivious-inference
bash "$p/build_preauth_guest.sh" "$build"
python3 -B "$p/check_startup_ptrace.py" "$service"
python3 -B "$p/build_recipient_origin_eif.py" \
    "$service" "$build/guest" "$client" "$gate" "$policy" "$build/diagnostic.eif" \
    --preauth-census "$build/helper" > "$build/guest-image.json"
cmp "$build/guest-image.json" "$p/startup-census-fixture/guest-image.json"
```

The kernel check extracts the executable from the enrolled EIF and follows x86-64 syscall 101 to the compiled ptrace implementation. It also checks the TRACEME and GET_SYSCALL_INFO dispatches. A live signed report records whether the guest actually authorized tracing. [Kernel check](check_startup_ptrace.py)

The first enrollment stopped at an unrecognized open after receiving the real service offer. The successor allows the fixed missing `/usr/local/ssl/openssl.cnf` file to produce `ENOENT` and checks that no descriptor was created. A second build reproduced the successor's helper, guest verifier, EIF bytes and PCRs. The ordinary service-bound recipient image was also rebuilt with its original enrolled digest. [First enrollment](startup-census-fixture/attempts/1/guest-image.json) · [Current enrollment](startup-census-fixture/guest-image.json)

## What the two signed transcripts establish

The admitted and refused diagnostics each recorded the same 73 syscall rows. Numbering from zero, row 71 records a successful `fcntl` on the input pipe and row 72 records entry to `read` on that pipe. The signed rows omit raw arguments. A separate replay of the enrolled executable verifies that row 71 calls `fcntl(0, F_DUPFD_CLOEXEC, 3)` and that every successful returned descriptor allowed by the helper, from 3 through 1023, reaches the single-thread syscall `read(returned_fd, buffer, 65)`. The helper checks the pipe identity, six saved return addresses, buffer and syscall site before reaping the child. [Signature, table and native descriptor replay](check_startup_descriptor.py) · [Runtime cut check](preauth-census/probe.c)

Verus interprets those exact rows using typed descriptors for the two input handles, frame, memory maps, policy, random source, network socket and executable. It proves that every observed operation is enabled, each projected prefix has the signed rows, all 65 private bytes remain unread and no input bytes have been returned. Both properties hold for any two 65-byte payloads, even when the fresh descriptor numbers differ. A stopping rule that reads only this report selects the same prefix in both runs. The model treats auxiliary descriptors by resource class and the input pipe as a single prepublished, closed-writer pipe. The extension to further runs requires the same ordinary syscall history and Linux descriptor effects checked by the enrolled helper. The signatures alone establish two diagnostic histories. They do not establish this history for every uninstrumented deployment or for a host observer of timing, raw numbers or memory. [Descriptor refinement](startup_descriptor.rs) · [Exact signed rows](startup_descriptor_table.rs)

The retirement theorem separately requires an aligned native client capture at this submitted read. Under the existing ownership and window checks it adds the post-authentication entry subtotal to the 35 handler and 57 single-thread reader instructions. The census itself supplies no elapsed time or instruction totals. [Application retirement theorem](retired_epoch.rs)
