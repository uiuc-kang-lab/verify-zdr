"""Check the original publisher and native reader together at each u64 decimal width."""
import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "padded-native-v2-live-events"))
import collector


def run_case(driver, address, accepted):
    with ExitStack() as stack:
        prompt_read, prompt_write = os.pipe()
        completion_read, completion_write = os.pipe()
        for fd in (prompt_read, prompt_write, completion_read, completion_write):
            stack.callback(os.close, fd)
        os.set_blocking(prompt_read, False)
        collector.channels(prompt_write, completion_write)
        collector.publish(collector.PromptNotice(address, accepted), prompt_write, completion_write)
        result = subprocess.run(
            [str(driver), str(address), str(prompt_read)], pass_fds=(prompt_read,),
            input=f"select {address}\n", text=True, capture_output=True, timeout=10, check=True,
        )
        expected = ["ready", "accepted" if accepted else "refused"]
        if result.stdout.splitlines() != expected:
            raise AssertionError((address, accepted, result.stdout, result.stderr))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path, help="compiled test_live.rs executable")
    driver = parser.parse_args().driver.resolve(strict=True)
    addresses = {0, 1, (1 << 64) - 2, (1 << 64) - 1}
    for exponent in range(1, 20):
        addresses.update(10**exponent + offset for offset in (-1, 0, 1))
    for address in sorted(addresses):
        for accepted in (False, True):
            run_case(driver, address, accepted)
    print(f"verified {2 * len(addresses)} collector-to-selection cases across all 20 u64 decimal widths")


if __name__ == "__main__":
    main()
