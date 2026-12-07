"""Compare original ARM64 returns with independent integer modular powers."""

import hashlib
import importlib.util
import subprocess

GUEST = (
    "BN_CTX_new",
    "BN_new",
    "BN_bin2bn",
    "BN_set_flags",
    "BN_mod_exp",
    "BN_bn2binpad",
    "BN_free",
    "read",
    "write",
    "__libc_start_main",
)


def run(work, client, clang, lld, qemu, symbols, intervals):
    from routes import HERE, E, P
    from native_set import B
    from dispatch import CLIENT
    import replay

    historical_path = HERE.parent / "client-p384/vectors.py"
    spec = importlib.util.spec_from_file_location("archived_public_points", historical_path)
    historical = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(historical)
    sources = set()
    for key, _, _ in historical.historical_signatures():
        x = int.from_bytes(key[1:49], "big")
        y = int.from_bytes(key[49:], "big")
        rhs = (x * x * x - 3 * x + B) % P
        if y * y % P != rhs:
            raise ValueError("inconsistent archived public point")
        sources.add(rhs)
    bounds = {0, 1, 2, 3, 5, P - 2, P - 1, *sources}
    for i in range(1, 6):
        radix = 1 << (64 * i)
        bounds.update((radix - 1, radix, radix + 1))
    rows = {(flags, base) for base in bounds for flags in range(8)}
    for row in intervals:
        low, high = row["low"], row["high"]
        rows.update((0, base) for base in (low, (low + high) // 2, high))

    def be(x):
        return x.to_bytes(48, "big")

    ordered = sorted(rows)
    packets = b"".join(bytes([flags]) + be(base) + be(E) + be(P) for flags, base in ordered)
    answers = b"".join(be(pow(base, E, P)) for _, base in ordered)
    asm = work / "public.s"
    subprocess.run(
        [
            clang,
            "-target",
            "aarch64-linux",
            "-ffreestanding",
            "-fno-stack-protector",
            "-Os",
            "-fno-vectorize",
            "-fno-slp-vectorize",
            "-fno-asynchronous-unwind-tables",
            "-S",
            HERE / "public.c",
            "-o",
            asm,
        ],
        check=True,
    )
    prefix = (HERE.parent / "client-p384/fixture.S").read_text().split("run_case:\n", 1)[0]
    names = {("libc_start" if k == "__libc_start_main" else k): symbols[k] for k in GUEST}
    runner = replay.old.build_linked_runner(
        client, work, clang, lld, names, prefix + asm.read_text(), CLIENT
    )
    results = {}
    for cpu in ("cortex-a53", "max"):
        proc = subprocess.run(
            [qemu, "-cpu", cpu, runner], input=packets, capture_output=True, timeout=150
        )
        if proc.returncode or proc.stderr or proc.stdout != answers:
            raise ValueError(
                f"wrong original ARM64 return on {cpu}: rc={proc.returncode}, bytes={len(proc.stdout)}"
            )
        results[cpu] = hashlib.sha256(proc.stdout).hexdigest()
    return dict(
        cases_per_cpu=len(rows),
        archived_distinct_rhs=len(sources),
        input_sha256=hashlib.sha256(packets).hexdigest(),
        output_sha256=results,
        interval_endpoints_and_midpoints=len(intervals),
        generic_flag_settings=8,
        archived_fixture_sha256=hashlib.sha256(historical.FIXTURE.read_bytes()).hexdigest(),
    )
