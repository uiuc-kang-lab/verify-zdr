# Typed public rows from a native response stop

The extractor replays the selected profile’s protected stop against the original socket log using the independently enrolled address, launch ID and available challenge. A licensed request nominates an address, call ordinal, socket leg, operation and demand. The reached response phase and operation must match that request. At a stop with a pending invocation the request must name that invocation. At a stop with only committed returns it must name the last return. Other cuts leave the requested reply unavailable. [Extractor](project.py) · [Protected stop replay](../padded-native-v2-stop-capture/README.md)

An available row carries the original entry and stop samples. A committed return also carries its original post-return sample and exact transferred bytes, including an empty receive on EOF. A pending invocation leaves the return field absent. Its clock sample comes from the original observer and dates the reached cut and observed status. The independent endorsement and its enrollment metadata stay protected. Prompt notices and local and service completion supply no fields to this socket projection. [Independent endorsement](../padded-native-v2-stop-qualification/README.md)

The proof puts the licensed observation in the existing envelope reply type with an empty private-delivery column. It uses the original retention test to show that credit requires two available and equal complete replies and a separately supported pair of successors. Equality includes the recorded clocks, demand, pending or returned status and exact returned bytes. An early cut contributes no reply. [Typed reply proof](rows.rs) · [Envelope retention](../padded-supported-reply-envelope/README.md)

The checker projects the pending and returned cuts of the archived first response-header read and final response send. It also checks a cut before the full challenge and rejects crossed addresses, ordinals, operations and demands and an unlicensed observation. The archived calls and the fixture’s derived cuts establish these individual rows. A release proof still needs custody for the actual capture, authorization for the particular public samples, mapping to the reached scorer action and successor, and both original conditional laws. [Checker](check.py) · [Verification receipt](evidence.json)

```sh
python3.11 -B proof/padded-native-typed-stop-rows/check.py
```
