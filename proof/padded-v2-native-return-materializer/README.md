# Materialize a protected signed V2 return

Use this helper with a digest-named signed serial route containing the
original returned-response nomination and the independently qualified
response frame. The helper replays the guarded route and exact native
return. It derives the receive request and before lane from the signed
stop, then writes their canonical timing artifacts.
[Route witness packaging](../padded-v2-route-witness-packager/README.md)
· [Native timing replay](../padded-v2-serial-release-bound/README.md#signed-timing-credit)

Choose a fresh destination beneath an owner-only directory. Select the
route digest independently before running the command.

```sh
python3.11 -B proof/padded-v2-native-return-materializer/materialize.py \
  "$PROTECTED_ROUTE_DIRECTORY" "$SELECTED_ROUTE_SHA256" "$PRIVATE_OUTPUT"
```

For an ordinary signed stop within the public response header, pass
`--header-selection "$PROTECTED_DESCRIPTOR"`. The descriptor identifies
the same route, the caller's current request and the current header lane.
[Hardware example](../padded-native-v2-header-return/README.md#replay)

The command prints the digest of a protected draft report with format
`fv-zdr/padded-v2-native-return-materialization/v1`. The output directory
contains the original signed route and its source files alongside the
native timing descriptor, typed observation, clock record, public reply,
complete reply and draft. All files are named by SHA-256 and accessible
only to the owner. The helper verifies the snapshots before publishing
the directory atomically and preserves any existing destination.

The draft's `unsigned_sample` includes the existing
`native_return_sha256` descriptor reference and verified wrapper bracket
at the original sealing sample. Its `public_sha256` and `ticket` can be
used when reviewing the exact host projection. An independent release
reviewer establishes the selected action and signal, authorization to
disclose timing, original full reply and successor, and the exact original
ticket occurrences and weights before signing an assignment. Original
deployment custody and the actual laws of both experiments remain
qualification inputs.

```sh
python3.11 -B -W error::ResourceWarning -m unittest discover \
  -s proof/padded-v2-native-return-materializer
```
