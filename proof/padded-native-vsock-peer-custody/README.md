# Sample the authorized relay's connected VSOCK peer

Construct `RelayVsockCustody` with the enrolled upstream TCP socket and original authorized relay PID, held pidfd, start tick and executable digest. Supply the expected CID from the trusted launch record and the selected guest port. The helper verifies TCP custody before and after each VSOCK sample. It resolves the relay's socket descriptors in the held process directory, briefly duplicates each through the original pidfd, checks its inode, and queries the actual connected VSOCK stream. [Custody sampler](peer.py) · [Original TCP guard](../padded-native-upstream-relay-custody/README.md) · [Linux pidfd permission and copy semantics](https://github.com/torvalds/linux/blob/v6.18/kernel/pid.c#L780-L852)

The sampled socket includes its inode and kernel cookie, both connected endpoint tuples, and the relay's exact aliases. The check requires one distinct connected VSOCK stream. Aliases must agree, and the connected peer must match the selected CID and port. Subsequent calls to `check(stream)` require the same binding. The duplicates close immediately after metadata inspection and perform no socket data operation. The caller retains the original socket and pidfd.

The sampler establishes local endpoint attribution at selected cuts. The operator still needs permission for pidfd duplication, original launch and CID custody, exclusive topology, the signed session identity, and timing qualification that includes these samples. The helper creates no VSOCK connection. The protected serial collector can opt in to these checks under a signed route installation. [Capture and signed review](../padded-native-v2-serial-qualification/README.md)

The local tests duplicate a socket from an owned subprocess and check its real inode and cookie. They inspect a harmless unconnected VSOCK descriptor when the local family is available. Connected CID, port, alias and race controls use mocked replies. [Tests](test_peer.py)

```sh
python3.11 -B proof/padded-native-vsock-peer-custody/test_peer.py
```
