# First application bytes on an enrolled V2 socket

The five-round schedule launches one worker, reads its offer, reads both Noise flights, and requests eleven bytes of the encrypted application request. Each flight read has a budget of 53 bytes for a complete 52-byte frame. This advances the public cursor to the next phase. The last read uses socket zero, phase three and offset zero. Its bytes come from the request prepared by the same retained session. [Schedule and certificate](request_prefix.rs)

The certificate requires issuance and approval under the selected nonce and policy, matching Noise operands, the request traffic key and the seal correspondence. Its four port operations use successive protected states. The buffered offer read consumes a public round between issuance and the first flight. An eligible sampled row gives equal public and private histories through round five for any final Boolean vote. The missed weight is bounded by the original weight of rows outside the certified set. The theorem supplies no positive lower bound on certified release weight. Response processing, private delivery and later stops require further correspondence.

Run the checker with the [qualified boundary and roster exports](../padded-session-port/README.md).

```sh
python3 -B proof/padded-port-request-certificate/check.py "$boundary" /tmp/v2-replay/roster
```

A stopping rule may inspect the joint history at each round and end the experiment immediately. The stopping theorem preserves the certified set and its missed-weight ceiling for every such rule. It applies to any schedule with a port certificate, including the five-round schedule above. At a continuing round it uses the same command, coins and two successor states. At a stopped round it requires no further port operation. This credits all previously certified rows while allowing additional rows to agree at earlier stops. [Stopping theorem](stopping.rs)

The strict replay rejected skipping the first flight's successor state, doubling the request read budget and allowing a fresh operation at a stopped cut. [Verification receipt](evidence.json)
