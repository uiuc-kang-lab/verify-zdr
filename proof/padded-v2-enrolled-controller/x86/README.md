# Enrolled V2 controller on x86-64 Linux

For an honest response routed to seat zero, the strict proof identifies exactly
when the controller makes the move required by the original packet source.
The slot must represent its original move history, the request must already
have spent its slot, the response must still be unused, and the public threshold
decision must equal the protected source's preparation bit. A refused request
also spends its slot. The first routed response after registration spends the
response slot even when the threshold refuses it. A repeated selection is public.
The theorem takes routing and slot representation as premises. [Response theorem](cut.rs)

The checker rebuilds the boundary, privacy and roster dependencies and compiles
the integrated controller with the pinned native verifier. A negative control
replaces agreement with protected preparation by a decision based on the
threshold alone. The checker requires a proof failure before compiling the
restored graph. It then links that library into the existing Linux pipe fixture.

Eight additional runtime cases cross both request bits with four threshold
cases, including equality at the cutoff, a zero cutoff and an unrestricted
cutoff. Each uses a real nonblocking pipe and the same router implementation.
The actions, router and erased witnesses are fixtures. Qualifying production use
still requires the installed router, descriptor custody, word distribution,
costs and stopped timing on the original execution laws.
[Runtime cases](response.rs) · [Verification receipt](evidence.json)

In the pinned x86-64 Linux proof environment, choose a new build directory.

```sh
source scripts/env.sh
python3 -B proof/padded-v2-enrolled-controller/x86/check.py "$WORK/controller-x86" \
  > "$WORK/controller-x86.json"
```
