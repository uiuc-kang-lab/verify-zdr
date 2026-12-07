# A single online size guard for the packet game

The public packet caller can now enforce the source-sized domain of the four one-encryption integrity leaves in every intermediate game. The executable wrapper takes the same typed command and owned buffers as the original dispatch. It checks the length of the argument selected by the channel before invoking the challenger. It passes the original argument, `use_original` flag and counter untouched. The same code works with either hidden arm and any implementation of the original `PacketPort` contract. The four local integrity terms of the worked example therefore have the previously proved weighted ideal subtotal **156,336 / 2¹⁰⁶** for this guarded program and its admitted resource vector. Real ChaCha20 advantages, runtime and deployment remain separate inputs.

| Public input | Accepted argument bytes |
|---|---:|
| Initiator request send configuration | 9–16,401 |
| Responder response send configuration | 10–61,450 |
| Responder receives request ciphertext and tag | 25–16,417 |
| Initiator receives response ciphertext and tag | 26–61,466 |
| Responder receives first handshake payload | 16 |
| Initiator receives second handshake payload | 16 |

The handshake length applies to the payload following the 32-byte public key. The outer stream-frame header is separate. The four other input channels have their original eligibility conditions. On an already ineligible oversized ask, the original driver returns its ordinary refusal. An eligible ask outside the domain stops the guarded caller immediately. The queue, hidden challenger, slot and invocation log are preserved at that boundary. A silent answer to an admitted query is still delivered to the policy and consumes its ordinary slot.

## Connecting the actual senders

The checker reconstructs the signed process `9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215`, runs CryptoVerif and checks all original sender declarations and the four transformed games again. For each role the alternate is the original plaintext when requested, or the role-specific dummy constructed from its Zero string. The secret bit then selects between original and alternate. The Verus article uses the exact repository definitions of Zero, the dummy bytes, the executable dummy generator, and the computational `cv` selector. For every typed send, role, flag, counter and bit, the selected plaintext has the guarded raw length and the same Zero string. This discharges the length comparison inside `prepare_msg`. A nonzero counter or a duplicate counter can still prevent encryption. The packet wrapper leaves these checks to the game.

In the original application scheduler the strengthened `sized_tick` invariant now covers the request and response send entries in its actual backend history, as well as the received entries from the preceding proof. The scheduler proof imports the strictly verified guard crate. It maps each backend call's real context, session and role, original bytes and flag into the typed input, and maps a first-flight exchange's key and tag directly. Its `source_join::unchanged` theorem gives exact equality of the complete guarded and original runs when every controlled forwarded wire has such an origin in those histories. The v1 backend input stores no numeric counter. The size proof is uniform over the projected counter. This per-wire correspondence is an explicit requirement when applying the zero-charge result to a real execution. The theorem does not assign that correspondence to arbitrary public port callers or transformed games.

## Transferring an arbitrary policy

The executable `prefixes::execute` drives the checked dispatch in a loop on separate local and challenger words. A caller can choose its next command using its local state and prior public replies. The mathematical `walk` has the same terminal caller, scheduler and hidden challenger states, completed-command count and cut flag. Within each fixed arm, `prefixes::first` proves that every completed guarded row is an exact prefix of the original execution. If the guard cuts, the next original invocation is its first out-of-range input. Otherwise the two complete runs coincide. The decision includes neither future bytes nor the oracle's unissued answer.

For arm `b`, let `p_b` and `g_b` be the original and guarded probabilities of the same public terminal vote. Let `f_b` be the original probability of reaching that first would-be size violation. With positive total weights in each arm, `prefixes::paired` proves

```text
|p_0 - p_1| ≤ |g_0 - g_1| + f_0 + f_1.
```

The proof uses the actual finite ticket weights and allows different denominators. A ticket with multiple later violations contributes its weight once. The terminal vote can read the caller's state and the public cut flag. Its state advances on genuine actions and replies. The same caller and vote operate in both arms. The mathematical comparison is valid for arbitrary populations. A computational interpretation requires feasible public initialization, legal access to the game, appropriate ownership of the two tapes, and a public caller with no hidden-state reference. The guarded gap uses one packet security term. Adding the two first-cut probabilities to the individual primitive leaves would duplicate the charge. Deployment measurements or another proof are needed to price those probabilities for an unguarded deployment.

The guard needs one constant-size decision on an already supplied vector and at most one extra lookup in the original indexed driver when a size check fails. Its decision reads zero payload bytes. The iterative driver uses constant extra control state and at most the tape length in completed commands, including early stops. With a tape of length `h` it examines at most `h` word pairs. Constructing and releasing the caller's buffers, the ordinary dispatch, caller callbacks, cryptography and outputs require their own resources. The proof makes no worst-case time assignment to those operations.

## Replay

```sh
python -B proof/packet-uniform-size-guard/check.py --sources "$PWD" \
  --verus "$ZDR_VERUS" --rustc rustc
```

The checker exports the guard from strict Verus and imports it into the source scheduler proof. It runs targeted negative controls, the original registered scheduler's send fixture, and ordinary Rust executions of the new loop against an explicit toy packet port. The toy caller exercises both endpoints and both just-outside directions for all six input classes, a denied oversized call, a silent answer, early policy stop, and a second violation after the first. Its adaptive branch uses the toy port's public start reply. Among eleven weighted tickets, the guarded program cuts two units in the first arm and seven in the second. In a separate nine-ticket population, the guarded votes are identically false and the ordinary vote counts are zero and five. Only the second arm has a nonzero first-cut mass, exactly five tickets. Dropping that term would contradict the original runs. These finite example frequencies are independent of deployment.
