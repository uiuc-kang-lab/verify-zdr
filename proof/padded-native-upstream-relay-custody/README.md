# Sampled custody for the enrolled upstream relay

The trusted launcher supplies the relay's original PID and held pidfd along with the already-connected observer socket and independently selected executable hash. The guard duplicates that pidfd, authenticates the process's executable through its held proc directory and identifies the original peer from the reversed IPv4 loopback tuple. The relay needs an established TCP row with a nonzero inode and a descriptor in that process referring to the inode. [Guard](guard.py) · [Selected relay digest](../padded-x86-nitro/build-evidence.json)

Call `RelayCustody.check(stream)` at each selected custody cut. Each check requires the original live pidfd, executable identity and metadata, local descriptor and tuple, and the same relay inode and descriptor set. The guard closes only its own handles. Keep the connected socket under the original trusted owner's exclusive control, and keep the sampled binding protected.

The serial capture additionally requires the original kernel start tick in its operator installation and checks at each reached upstream callback. [Guarded serial installation](../padded-native-v2-serial-qualification/README.md)

The guard records local attribution at sampled cuts. Multiple proc records contribute to a sample. VSOCK destination, exclusive topology, effects between samples and the timing cost of these checks need separate qualification. The caller must obtain the pidfd from the original authorized launch and retain enrollment custody. A relay that has yet to accept or whose descriptor set changes makes this check fail closed.

The tests use real local subprocesses and TCP sockets. They check relay ownership, wrong PID and hash, replacement of a relay descriptor while its TCP stream stays live, reconnection, executable replacement under the same pidfd, and process exit. [Tests](test_guard.py)

```sh
python3.11 -B proof/padded-native-upstream-relay-custody/test_guard.py
```
