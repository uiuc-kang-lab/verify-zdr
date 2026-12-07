# Held-out test of a public Qwen timing simulator

Freeze the eight rows of prospective-evidence.json at commit 16ef2251 as
calibration. Select one row uniformly using three random bits. Emit its
complete ordered response-body read sizes and add an independent uniform
integer from −8,388,608 through +8,388,607 ns to its header delay (24 bits).
This window is an engineering choice fixed before validation. The simulator
models the public projection and returns no failure on this calibration set.

Validate on eight new, consecutive Nitro launches of the pinned Qwen
image with public hello and a two-token budget. Include every slot once.
Count any failed or unverifiable launch as a single distinct failure symbol.
Stop acquisition after an unsafe cleanup and mark subsequent slots as failures.
On each completed row, measure the elapsed time from final upstream request
send return to complete header return and retain the full body-read pattern.

For each nonnegative integer deadline, compare the two joint distributions
of the failure symbol or (read pattern, header arrived by deadline). Report
the largest total variation over all deadlines, with a witness. Also score
the old two-delay simulator on these same rows, and report the distance
when exact nanoseconds are disclosed. Weight the eight validation slots
equally. These are exact finite-law comparisons with fresh held-out hardware
data; extrapolation to the deployment population is a separate question.
