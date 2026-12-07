# Bind a signed serial return to the current native read

The adapter replays the operator installation and distinct observer signatures using the existing qualifier and both independently pinned keys. The observer signature binds the enrolled session, original socket log, exact authorized receive request and full model frame. The adapter also checks the independently supplied current request and current addressed lane against that signed result before constructing the local proof input. [Signed intake](verified.py) · [Serial qualifier](../padded-native-v2-serial-qualification/qualify.py)

The protected output supplies one `rows::Stopped` observation with a committed `RelayReceive` and its original global callback ordinal. It keeps the exact bytes or EOF, frame cut, physical demand, and before and after lane counters. It preserves the recorded wrapper-before and wrapper-after samples and the sealing bracket. The wrapper-before sample dates the wrapper bracket. The observation supplies no synthetic pending event or kernel-entry time. [Typed observations](../padded-native-typed-stop-rows/rows.rs) · [Addressed native successor](../padded-native-stop-successor/README.md)

Use the existing qualification inputs for the enrolled response return, including `--authorized-return`, `--response-frame` and `--observer-signature`. Supply `--current-request` from the selected typed action and `--current-lane` from the reached model state. Its JSON has `ticket` with `socket`, `phase`, `offset` and `budget`, plus `have` and `closed`. Supply a new protected `--output` path. Keep the output and its source evidence in trusted custody.

```sh
python3.11 -B proof/padded-native-v2-signed-return-cut/verified.py \
  "${qualification_args[@]}" --current-request "$CURRENT_REQUEST" \
  --current-lane "$CURRENT_LANE" --output "$PROTECTED_CUT"
```

The adapter supplies the native fields for a direct return. Proving the selected typed action, environment signal, timing authorization, exact driver successor and original marginal law still requires their application certificates. The fixtures use retained traces and ephemeral credentials to exercise signature verification and exact lane and return matching. [Tests](test_verified.py)

```sh
python3.11 -B proof/padded-native-v2-signed-return-cut/test_verified.py
```
