# Match a signed terminal receive to the reached V2 lane

The intake replays the operator's installation and the independent observer's
stopped endorsement. It matches the terminal callback's original address,
global ordinal, direction, and demand to the selected response read. It
replays the committed socket bytes up to that callback and checks the
original model lane and exact reached response prefix.
[Signed intake](verify_terminal.py) ·
[Serial qualification](../padded-native-v2-serial-qualification/README.md)

The owner-only output identifies the observed terminal outcome and the
retained prefix. The bracket identifies the sealing operation. The intake
does not infer whether the failure was visible to the host and supplies no
pending event, receive bytes, or syscall time for that failure. Until
separate evidence qualifies its visibility and corresponding stopped law,
the application keeps the trial's weight uncovered.
[Original-weight accounting](../padded-partial-packet-realization/README.md)

Use the signed stop arguments from the serial qualification and additionally
provide `--current-request`, `--current-lane`, and a new `--output` path.
The request and lane use the same fields as the signed return intake.
[Current request and lane](../padded-native-v2-signed-return-cut/README.md)

```sh
python3.11 -B proof/padded-native-v2-signed-terminal-cut/test_verify_terminal.py
```
