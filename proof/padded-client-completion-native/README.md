# Local receipt completion on the selected x86 client

The eligible completion event is the taken edge from ELF virtual address `0x1ca89f` to `0x1ca90a` in the selected client's padded delivery routine. The branch tests for `0xff` from the linked receipt writer. Reaching it requires a successful authenticated open with the expected plaintext length, a successful unpack and a complete local write of the four-byte receipt header and 32-byte digest on the original stream. The decoded record is still in trusted client memory at this cut. All four valid protocol statuses use the same success edge once their record passes unpack and their local receipt write completes. [Control-flow checker](check.py) · [Machine operands and symbolic loop checks](../padded-x86-nitro/native-request-seal.json) · [Authenticated open](../padded-x86-nitro/native-poly1305-evidence.json)

The checker decodes the four functions from the executable named by the V2 profile. It checks that the main routine reaches the original request call at most once, the request reaches the original delivery call at most once, and each delivery crosses the gates in order before taking the completion edge. It checks the fixed digest length that excludes the writer's empty-body shortcut. The receipt loops and the earlier operand proof use ordinary returning ABI calls and in-bounds kernel write counts. An interrupted or nonreturning path supplies a completion event only if it actually takes the checked edge. The checker rejects assigning the event to successful unpack before writing or to the receipt-writing failure edge. [Verification receipt](evidence.json)

A trusted implementation can observe this cut with the original client and enrolled attempt identity. The retained ELF has no explicit notification hook. Deployment must establish custody of the trusted observer and bind the event to the same client instance without exposing private data. The cut precedes outer request cleanup and stdout delivery. Service confirmation depends on the service's separate receipt read and remains a separate outcome. [Private stdout delivery](../padded-x86-nitro/README.md#native-x86-client-and-service) · [Service confirmation and strict receipt prefix](../padded-x86-nitro/README.md#client-delivery-with-an-incomplete-service-receipt)

Run the replay on a host with Python and Capstone. It decodes the retained x86 client without running its machine instructions.

```sh
python3 -B proof/padded-client-completion-native/check.py
```
