# Prospective Qwen deadline and body-read measurement

Run eight consecutive fresh launches on the available Nitro parent, in order,
with the rebuilt x86 Qwen image, the stock public hello input, and two tokens.
Before collecting outcomes, fix the event to be any of the following:
the exchange fails to complete or verify, the header returns more than
2,200,000,000 ns after the final upstream request send returns, or the
response body takes more than one upstream read. Preserve failures. Stop
after an unsafe cleanup and score all unperformed slots as failures.

Compare each slot with both equiprobable outcomes of the existing public
two-delay simulator. It completes in one body read and both its modeled
header delays are below this threshold. Its acceptance probability for the
specified event is exactly zero. Score timestamps in the public projection.
The physical run and simulator use the same test and public input.

Report the observed difference and a one-sided 95% upper bound on the
average of the eight conditional real event probabilities given the history
before each slot. For the eight binary outcomes, the martingale Hoeffding
bound gives observed rate plus sqrt(log(20)/16), clipped at one. This
estimand allows changing conditional probabilities on this parent.
Extrapolation to future parents, prompts, schedules, or different tests
requires additional evidence.
