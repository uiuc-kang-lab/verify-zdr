# Trusted client completion after the local receipt

The client records one internal completion event for the enrolled session after two trusted results reach that session. The original response must authenticate and decode for the pending request. The original receipt writer must then return success for the entire 36-byte frame. The event contains only the session ordinal. A pending receive or receipt write, rejected authentication or decoding, a failed receipt write, and a repeat callback leave the event absent. The checked publisher and state transition add no wire traffic or public observation. [Trusted client state machine](event.rs) · [Existing padded receipt contract](../padded-delivery-receipt/receipt.rs)

The service independently confirms after its own receipt read returns the exact four-byte length header and all 32 bytes of the digest of its retained response ciphertext. A service read that has yet to return remains pending. The checked examples permit client completion while the service read is pending, client completion followed by a service refusal after 35 bytes, and service confirmation before the client receives its local write result. The theorem counts the event at most once over any finite reached history, including arbitrary interleavings and stops. The addressing invariant keeps each event and transition with its enrolled session. [Read classifier and stopped-prefix proof](event.rs) · [Native receipt confirmation](../padded-x86-nitro/README.md#receipt-outcomes-in-the-stopped-application-bound)

An authenticated terminal error status can complete the protocol and produces exactly the same internal marker as a successful status on that session. Private caller delivery additionally requires a successful decoded status, authorization of the original recipient, and qualified completion of the actual output. The delivery check has its own one-use gate. The model compares these separately supplied outcomes at their original cuts. A reported zero exit or an accepted partial stdout write is insufficient to establish the output premise. [Caller and output qualification](../padded-x86-nitro/native-client-output.json) · [Native collector limitations](../padded-x86-nitro/README.md)

The standalone replay assumes that the trusted adapter delivers the actual decoder and receipt-writer results, the service read comes from its original stream, and the enrollment ordinal stays bound through all three operations. The state machine uses those premises to prove the event and delivery rules. The replay binds the receipt width and the native client identity to the checked completion edge. Deployment must wire the marker at that edge and preserve the qualified recipient and output evidence. [Selected receipt source](../padded-delivery-receipt/README.md) · [Native completion edge](../padded-client-completion-native/README.md)

Replay from the pinned Verus environment.

~~~sh
python3 -B proof/padded-client-completion-event/check.py
~~~

[Verifier and mutation controls](check.py) · [Strict receipt](evidence.json)
