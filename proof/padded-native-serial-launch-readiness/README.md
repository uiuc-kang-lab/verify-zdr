# Prepare the original guarded serial launch before forwarding

The readiness adapter verifies the existing operator-signed VSOCK installation and exact independently pinned Nitro records. The supplied prior inventory must be empty. The original launch record and single running entry must agree on the signed launch ID, CID and all supplied launch fields. The running entry must be non-debug and carry the selected policy's PCRs. [Readiness checker](readiness.py) · [Signed guarded installation](../padded-native-v2-serial-qualification/README.md)

`prepare` samples the original held relay pidfd, start tick, executable and owned idle loopback listener. It reads the trusted process's procfs records and opens no connection. The independent observer signs the resulting protected statement, which binds those samples to the original inventory and installation bytes. After capture, `verify` can replay the statement and optionally match it to the controller's exact independently pinned lease claim. [Controller lease](../padded-native-serial-launch-custody/README.md)

Pass the existing signed guarded installation inputs, the exact `--before`, `--launch` and `--running` files and their `--expected-*-sha256` values. Use the original held `--relay-pidfd` with `prepare`. Use `--statement` and the detached `--observer-signature` with `verify`. Select a new owner-only output path for either command. The optional `--lease-claim` and `--expected-lease-sha256` bind the corresponding durable claim.

The operator and observer establish that the inventory files came from the trusted host at the stated stages and that their ready sample preceded application capture. The readiness checks cover sampled listener ownership and measurements. The live route, exclusivity between samples and deployed timing still require the guarded capture and its qualification.

Tests probe a real owned subprocess listener without connecting. Signed replay uses archived Nitro records, ephemeral credentials and a local listener substitution. [Tests](test_readiness.py)

```sh
python3.11 -B -m unittest discover -s proof/padded-native-serial-launch-readiness
```
