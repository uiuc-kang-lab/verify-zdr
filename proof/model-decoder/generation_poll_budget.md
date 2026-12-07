# Cancellation queries made by the production generator

One invocation of the generic Qwen generation routine can ask its cancellation callback at most **2,304 times** under the production limits of 2,048 context positions and 256 new tokens. The proof checks each of the four callback sites in the actual generic Rust control flow. Immediately before calling the callback, the verifier establishes that issuing one more query fits the budget. A prefix may stop while that query is outstanding. [Source checker](check_generation_poll_budget.py) · [Poll contracts](generation_poll_budget.rs)

For a prompt of `p` encoded tokens, context capacity `c`, and requested maximum `m`, the proof gives these bounds.

| Input | Maximum callback queries |
| --- | ---: |
| Empty prompt or prompt longer than the context | 0 |
| Valid nonempty prompt with zero new-token budget or exactly full context | 1 |
| Remaining inputs with room to generate | `p + 2 × min(m, c − p)` |

When generation completes with `g > 0` tokens, it made exactly `p + 2g` calls. The caller first polls once, then once before each prompt decoder step. During generation it polls before each selection and before each decoder step that follows a nonterminal selection. Successful zero-token completion makes one call. The accounting permits errors that return before generation starts. The upper bound follows because the prompt and the generated prefix together fit the context, and the generated prefix also fits the token budget.

The source checker retains the original generic functions. It stages a second copy, adds a proof-only observation sequence, and records the return of the original callback at each actual call. The program still branches on that callback’s return. On cancellation the final completed poll is true and each earlier poll was false. Every completed poll is false on success or error. The usual generator postconditions still apply, including the generated prefix on success and output clearing on cancellation. Each proof mutation must fail in its designated function. [Generation source](../../src/generation_verified.rs) · [Production limits](../../tee/producer/src/lib.rs)

The erased comparison runs both functions on the checked BF16 weights with a stateful callback. It covers early validation, zero budget, full context, a successful token, and cancellation at the first poll, before prefill, before selection and after emission. It compares the actual call counts, result and output tokens. The machine proof identifies the inline and out-of-line poll decisions on the two selected service ELFs. Connecting the entire dynamic source poll sequence to every native and ideal observation in a deployment remains a separate obligation. [Runtime fixture](generation_poll_vectors.rs) · [Native ppoll](cancellation_poll.md) · [Evidence and tool versions](generation_poll_budget_evidence.json)

Run in the pinned proof environment with the approved Qwen weights.

```sh
source scripts/env.sh
python3 proof/model-decoder/check_generation_poll_budget.py --weights "$WEIGHTS" > /tmp/generation-polls.json
cmp /tmp/generation-polls.json proof/model-decoder/generation_poll_budget_evidence.json
```
