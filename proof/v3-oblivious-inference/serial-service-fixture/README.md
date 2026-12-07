# Serial service relay with receipt byte cuts

This development profile uses the enrolled two-guest private-completion application. The public-fixture host prepared the caller before the service proxy started, then read the 65-byte fixture after proxy birth. The proxy forwarded the inner service flights sequentially on its existing thread. The outer relay submitted one byte per successful socket operation. [Serial protocol](../serial_service_proxy.py) · [Fixed outer relay](../private_fixed_relay.py)

The launcher recorded four thread births around each same-action signed receipt, in order:

1. Before forwarding the outer request.
2. Before forwarding its last authenticated ciphertext byte.
3. After reading the first byte of the outer response's length prefix.
4. After reading the entire response, before forwarding it to the caller.

The two inner cuts give a lower and upper bound on launcher retirement when the origin dequeued the qualified notification and signed completion. This interpretation requires faithful birth-sweep observations, ordered transport for the same verified stream, and the source-order relation for the enrolled program. The last request byte must be available before the origin can open the request. It then runs delivery, obtains the NSM signature, builds the padded response and seals it before emitting any bytes of its response header. [Source and byte-order proof](../signed-receipt-order.md) · [Staged build evidence](source-order.json) · [Signed actions and measured intervals](verified.json)

Use `private_completion_hardware.py collect` with `--receipt-cuts --fixed-relay --serial-service --response-prefix-cut` on fresh enclave lifetimes for each public fixture. Replay from the repository root with the pinned guest verifiers:

```sh
python3 -B proof/v3-oblivious-inference/private_serial_completion_pair.py \
  proof/v3-oblivious-inference/serial-service-fixture \
  /path/to/verify-private-ingress /path/to/verify-public-offer /path/to/verify-private-completion
```

Rebuild the origin and the public verifiers with `build_private_completion.sh NEW_OUTPUT_DIRECTORY`. The build checks the pinned origin ELF and the receipt ordering on the staged source, and writes `receipt-byte-source-order.json`.

| Fixture | Enrolled host tasks | Complete host interval | Host at receipt, coarse markers | Host at receipt, byte markers |
| --- | ---: | ---: | ---: | ---: |
| Admitted | 74 | 196,071,510 | 34,987,769–136,652,315 | 35,641,266–78,079,659 |
| Refused | 72 | 195,987,698 | 34,992,227–136,628,268 | 35,647,270–78,054,750 |

Counts are relative to the service proxy birth. Both signed actions completed with zero Docker CLI instructions and zero service-proxy children in this window. The byte cuts reduce uncertainty to 42,438,393 and 42,407,480 launcher instructions, respectively. The Python proxy retired 42,295,153 and 42,263,830 instructions between the coarse markers. Both outer offers were 4,671 bytes. Inner service offers were 4,671 and 4,670 bytes. The capture brackets the host portion of the receipt stamp. Guest retirement, the exact dequeue count and the distribution across private executions still require evidence.
