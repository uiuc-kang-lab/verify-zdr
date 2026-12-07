# First returned response header in the native reply certificate

The pinned TCP observer replay reconstructs the first upstream response-header receive in three archived native x86 sessions. Each call returned the four bytes `00 00 f0 1e`. At the next observer state the same addressed stream retains those bytes, the next receive requests 61,470 bytes, and the relay has forwarded zero response bytes to the client. The address identifies the original enrolled observer stream within the fixture. At this single-session cut the relay still holds the response and the client cannot yet deliver it. [Native socket replay](../../tee/release/observer_tcp_returns.py) · [Archived sessions and clock commitments](../padded-native-v2-event-brackets/evidence.json)

The reply includes the original call ordinal and demand, exact returned bytes, and both recorded clock samples. The Verus proof permits any actual return time in that row's bracket. The recorded post-return sample guarantees the reply has returned even when the underlying time is unknown. The proof matches the complete projected reply and actual projected successor against the timing certificate and derives a normalized one-poll certificate. Each archive paired with its exact projected replay earns credit even when the hidden times chosen within the interval differ. The three cross-archive pairs with matching bytes have different recorded clock samples and earn no credit. [Reply and successor proof](observer.rs) · [Timing certificate](../padded-reply-bracket-agreement/README.md)

The verified successor describes the observer cursor and this fixture stops at that cut. Applying the result at a release action requires a correspondence from the actual native endpoint and application continuation to those fields, with its full permitted reply, supported actual successor, matched prior history and original conditional law. The native archives are individual observations, and the cross-archive controls are proof comparisons of their projected rows.

Run the pinned Verus replay with Python 3.11 or later.

```sh
python3.11 -B proof/padded-native-response-certificate/check.py
```

The controls reject replacing the observed clock sample with zero or marking the four received bytes as forwarded. [Replay checker](check.py) · [Strict receipt and archived rows](evidence.json)
