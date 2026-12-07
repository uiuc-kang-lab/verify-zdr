# Authenticated exchange on refused input

The private fixture is 65 ASCII `x` bytes without a newline. The genuine client reads the length-65 preloaded envelope. The cover client reads the ordinary preloaded cover prompt, and its credentialed owner runs the enrolled encoder on the 65 private bytes. Both client roles send a fixed-size encrypted request, authenticate the response and send its receipt before the 210-second observation.

Each role returned readiness 0 with zero addressed bytes. The cover owner recorded rejection, the authenticated request cue, local ticket 0 and the private 16-byte record `56334131000000000000000000000000`. The encrypted request, response and response receipt had payload widths 1,081, 46 and 32 bytes respectively in both launches.

At 900 ms after each observed receipt, the genuine reader had returned EOF and the cover reader had yet to enter its EOF read. Their observed read-return sequences necessarily differed from 899,241,701 ns until 900,361,584 ns. Both cumulative byte counts stayed at zero. One epoch per role measures these two executions. [Paired replay](pair.json)

Rebuild `build.sh "$build" --uniform-exchange-recipient`. With the enrolled EIF, verifier, client, encoder and private reference available, replay both original traces as follows.

```sh
p=proof/v3-oblivious-inference
mkdir -p "$bundle"
python3 -c 'import sys; sys.stdout.buffer.write(b"x"*65)' > "$bundle/refused65"
for role in genuine cover; do
    tar -xzf "$p/uniform-exchange-refused-fixture/$role.tar.gz" -C "$bundle"
done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile uniform-exchange-recipient-v1 --fixture-case refused65 \
    --private-prompt "$bundle/refused65" --require-private-notification \
    --reference-binary "$bin/v3-verified-recipient"
```
