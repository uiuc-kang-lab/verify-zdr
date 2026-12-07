# Observable confidentiality review record

These are separate internal AI-agent source reviews. Reviewers checked components
outside their own implementation ownership. They are not an external audit or
verification of the compiler, cryptographic libraries, Linux, or Nitro hardware.
The [claim inventory](observable-confidentiality.md) specifies the exact boundary.

## Findings resolved

* The original public-packet predicate checked format/length without sufficient
  phase origin. The server now binds its public second message to the actual
  completed Noise transcript of the attested offer, and binds response encryption
  to that transport. The client receipt is the hash of the actual authenticated
  incoming ciphertext. Substituting response scratch as a handshake packet or
  hashing plaintext as a receipt must fail semantic proof mutations.
* Successful-message histories alone did not count failed crypto calls. The
  nonce primitive contract now counts attempted encrypt/decrypt operations, and
  the checked reservation precedes the actual primitive call. Failed calls burn
  both directions; repeating the primitive call is a rejected proof mutation.
* An inherited SIGCHLD ignore/auto-reap disposition could invalidate the
  supervisor's child-PID ownership premise. Pre-secret hardening now resets
  SIGCHLD to its default disposition with no auto-reap flag. Only the verified
  supervisor waits for that child. On a wait error it attempts SIGKILL, then
  requests poweroff; a failed signal is not treated as confirmed child death.
* Unknown inherited descriptors were additional possible output paths. The guest
  now closes descriptors above stderr before opening NSM or creating secrets;
  missing close_range support fails before session work. Stdout/stderr/stdin are
  redirected to /dev/null, and dumps are disabled.
* A killed supervisor cannot execute shutdown or park. Documentation explicitly
  relies on parent-death handling, no restart and continued private-memory
  protection for that stopped epoch, without a termination/liveness claim.

## Review scope

The lifecycle reviewer inspected the observer theorem and public-origin bridge,
and checked that residual memory is distinguished from physical disposal. The
client/freshness reviewer inspected actual protocol writes, handshake and receipt
origins, capability propagation and the native cryptographic adapter. The parent
review inspected SIGCHLD/PID ownership, source-to-runtime wiring, response-record
noninterference, and the distinction between computational and symbolic secrecy.

The generic observer lemma is not an unconditional privacy classifier for any
caller-created Public descriptor. Its deployment interpretation requires the
actual phase-origin postconditions and named real-to-ideal cryptographic premise.
Nor does it hide semantic inference from allowed metadata. Those limitations are
explicit and must survive future API/refactoring changes.

## Evidence

The release gate checks the full boundary, actual producer and inference source,
all existing proof regressions, new observer/client-freshness/lifecycle/effects
regressions, runtime tests, optimized crypto cleanup tests, package/release tests,
and the actual encrypted model route. A clean candidate receipt binds exact
source/dependency/tool bytes, commands and logs; its recorded results are the
authoritative counts. Linux ARM64 and x86-64 builds check target compatibility,
not actual Nitro isolation, hardware erasure or guest shutdown behavior.
