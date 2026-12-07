# Comparing stopped raw histories by their returned bytes

The application bound compares each physical return using its byte sequence, ticket, cut and demand. EOF, interruption and failure stay distinct. Every round retains the signal and its private replies. Ordinary application events and the final stopping flag are preserved. Thus two different backing vectors that expose the same returned bytes no longer incur a discrepancy solely because equality of their concrete representations is unavailable. [Projection and pointwise refinement](projection.rs) · [Observer’s declared input](../padded-raw-return-driver/driver.rs)

The proof reconstructs the same ordinary application replay from equal projected histories. Both arms’ shared scorer consequently receives equal saved state, private inbox and full byte history. This discharges the vote-agreement condition using the scorer’s actual inputs. For available witnesses with the same additional observation, the cost is exactly zero when the projected cuts agree. It never exceeds the earlier concrete-cut cost under that condition. [Shared scorer proof](projection.rs) · [Original exterior join](../padded-raw-application/README.md)

Each witness must additionally supply both the source and packet values for any separately admitted side observation. Either missing value costs one, including when both are missing. Unequal values cost one even when every returned byte, application event and private reply agrees. A model with no additional observation can supply a present unit value on each side. For timed or access-observing deployments the values must describe their actual admitted observations, including order. This does not implement new feedback into the byte-aware policy. If the policy responds to such feedback, its decisions must already be represented by the underlying experiment, or require a further correspondence.

The final normalized bound retains the original primitive term plus the two projected exterior costs divided by their respective arm masses. It reuses the finite conditional law, two independently supplied source laws, packet marginals and numerical tester fee from the application join. Positive-weight missing and differing records remain in their original populations. [Final application theorem](projection.rs)

## Reproduce

Run in the qualified Rust and Verus environment.

```sh
python3.11 -B proof/padded-raw-byte-cuts/check.py > /tmp/raw-byte-cuts.json
```

The checker challenges the returned bytes, consulted stop, additional observation and ideal-arm cost. [Checker](check.py) · [Receipt](evidence.json)
