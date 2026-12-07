"""Reduce replayed cooperative caller counters under the enrolled native trace premises."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from host_task_lifecycle import require
from private_proxy_input_pair import remaining_host_at_receipt

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def provider_costs(sender, stdin, provider):
    require(provider["caller_sha256"] == sender["caller_sha256"] and
            all(provider[k] == stdin[k] for k in ("libc_sha256", "loader_sha256")) and
            provider["base_instructions"] == sender["priced_instructions"],
            "caller or provider enrollment differs")
    calls = []
    for routine, width in sender["bulk_calls"]:
        if routine == "memcpy":
            calls.append(provider["copy_length_classes"][str(width)])
        elif routine == "memset" and width == 6:
            calls.append(provider["fill_page_classes"])
        else:
            require(routine == "calloc", "unknown bulk routine")
    prices = provider["normalized_call_prices"]
    require(len(calls) == len(prices) == 12 and
            all(price in options for price, options in zip(prices, calls)),
            "normalized prices differ from the enrolled call classes")
    envelope = [sum(min(c) for c in calls), sum(max(c) for c in calls)]
    require(envelope == provider["independent_class_envelope"] == [628, 661] and
            sum(prices) == provider["normalized_total"] == 644,
            "provider subtotal differs from receipt theorem")
    return envelope, sum(prices)


def reduce(report, elf):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    cooperative = read(HERE / "caller-ready-order.json")
    if digest == cooperative["caller_sha256"]:
        order, name, prefix = cooperative, "cooperative", "ready"
        call, expected = order["request_call"], (0x18f9d9, 0x18e790, 8465)
    else:
        name, prefix = "reserved", "reserved"
        order = read(HERE / "reserved-caller.json")
        call, expected = order["submit_call_pc"], (0x18fcda, 0x18e550, 8326)
    stdin = read(HERE / f"{prefix}-caller-read.json")
    sender = read(HERE / "outer-request-setup.json")[name]
    require(report["enrolled_caller_order"] == order and
            all(profile["caller_sha256"] == digest for profile in (order, stdin, sender)),
            "caller image or replayed order differs")
    target = sender["request_entry"]
    require((call, target, sender["priced_instructions"]) == expected and sender["last_call_pc"] == 0x187a83,
            "sender trace endpoints differ from the receipt theorem")
    disassembly = subprocess.check_output(
        ["objdump", "-d", f"--start-address={call}", f"--stop-address={call + 5}", str(elf)],
        text=True)
    require(re.search(rf"^\s*{call:x}:\s+e8 (?:[0-9a-f]{{2}} ){{3}}[0-9a-f]{{2}}\s+call\s+{target:x}\b",
                      disassembly, re.MULTILINE), "stdin trace does not call enrolled sender")
    count = sender["priced_instructions"]
    require(count == sum(sender["by_routine"].values()), "sender subtotal differs")
    low = stdin["after_first_syscall"]
    high = stdin["complete_instructions"] + len(stdin["after_send_syscall_before_stdin"])
    require([low, high] == stdin["opening_to_request_instructions"] == [211, 305],
            "stdin suffix differs")
    funded = [count + low, count + high]
    envelope, normalized = provider_costs(sender, stdin, read(HERE / "outer-request-libc.json")[name])
    release = read(HERE / "caller-request-release.json")[name]
    extra = release["through_before_body_syscall"]
    require(release["caller_sha256"] == digest and release["first_tcp_write"] == sender["first_write"] and
            release["send_lengths"] == [4, 154] and release["prior_full_send_grant"] == 4 and
            extra == release["caller_instructions"] + release["libc_instructions"] == 93,
            "different sender release trace")
    results = []
    for trial in report["trials"]:
        row = {"id": trial["id"], "qualification": trial["qualification"]}
        if trial["qualification"] == "passed":
            total = trial["late_opening"]["detached_opening_to_receipt"]
            row.update(detached=total, priced=funded, residual=remaining_host_at_receipt(total, funded))
            for case, (start, end) in (("given_provider_classes", envelope),
                                       ("given_normalized_layout", [normalized, normalized])):
                covered = [funded[0] + start, funded[1] + end]
                row[case] = dict(priced=covered, residual=remaining_host_at_receipt(total, covered))
                release_price = [n + extra for n in covered]
                # A narrower qualification can be contradicted by the raw PMU.
                # Preserve the base result in that case.
                if release_price[0] <= total[1]:
                    row[case]["given_full_header_grant"] = dict(
                        priced=[release_price[0], min(total[1], release_price[1])],
                        residual=remaining_host_at_receipt(total, release_price))
                else:
                    row[case]["given_full_header_grant"] = "inconsistent with measured upper bound"
        results.append(row)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verified_report", type=Path)
    parser.add_argument("caller_elf", type=Path)
    args = parser.parse_args()
    print(json.dumps(reduce(read(args.verified_report), args.caller_elf), indent=2))
