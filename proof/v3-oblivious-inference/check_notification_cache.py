"""Read or replay the cache sharing domains against both placed notification records."""
import argparse
import json
from pathlib import Path

from standby_worker import cpu_set

CPU = Path("/sys/devices/system/cpu")
HERE = Path(__file__).resolve().parent
ROLES = ("genuine", "cover")


def collect():
    before = cpu_set((CPU / "online").read_text())
    rows = {}
    for cpu in sorted(before):
        caches = {}
        for index in (CPU / f"cpu{cpu}" / "cache").glob("index*"):
            def value(name):
                return (index / name).read_text().strip()
            key = f"L{int(value('level'))}-{value('type')}"
            if key in caches:
                raise ValueError(f"duplicate {key} on CPU {cpu}")
            caches[key] = dict(id=int(value("id")), cpus=sorted(cpu_set(value("shared_cpu_list"))),
                              line_bytes=int(value("coherency_line_size")))
        rows[str(cpu)] = caches
    if cpu_set((CPU / "online").read_text()) != before:
        raise ValueError("online CPUs changed during cache inventory")
    return rows


def check(rows, placement, require_latch_line=False):
    cpu, core, private = placement["cpu"], set(placement["core"]), set(placement["private"])
    if not core.isdisjoint(private) or cpu not in core:
        raise ValueError("invalid placed core")
    online = {int(key) for key in rows}
    if online != core | private:
        raise ValueError("different online CPUs from enrolled placement")
    endpoint = rows[str(cpu)]
    if not {"L1-Data", "L1-Instruction", "L2-Unified", "L3-Unified"} <= endpoint.keys():
        raise ValueError("missing an enrolled notification cache level")
    for at in online:
        for key, row in rows[str(at)].items():
            domain = row["cpus"]
            if at not in domain or domain != sorted(set(domain)) or not set(domain) <= online:
                raise ValueError(f"inconsistent sharing list for {key} on CPU {at}")
            matching = sorted(i for i in online if rows[str(i)].get(key, {}).get("id") == row["id"])
            if matching != domain:
                raise ValueError(f"cache IDs and sharing lists disagree for {key} on CPU {at}")
    if require_latch_line:
        for caches in rows.values():
            if caches.keys() != endpoint.keys() or any(row.get("line_bytes") != 64 for row in caches.values()):
                raise ValueError("isolated latch requires complete 64-byte coherence line records")
    if endpoint["L3-Unified"]["cpus"] != placement["topology"]["last_cache_cpus"]:
        raise ValueError("last-level cache differs from placement capture")
    return {key: dict(domain=row["cpus"], private_cpus=sorted(private.intersection(row["cpus"])),
                      within_core=set(row["cpus"]) <= core) for key, row in sorted(endpoint.items())}


def check_epochs(rows, profile):
    reports = []
    for role in ROLES:
        path = HERE / f"{profile}-accepted-{role}-fixture" / "placement.json"
        reports.append(check(rows, json.loads(path.read_bytes()), profile in ("isolated-latch","stack-latch","blocking-receiver","receiver-clock","matched-stdio")))
    if reports[0] != reports[1]:
        raise ValueError("cache placement differs between epochs")
    return reports[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--capture", type=Path)
    mode.add_argument("--replay", type=Path)
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--isolated-latch", action="store_true",
                        help="check isolated latch epochs and their 64-byte coherence lines")
    profiles.add_argument("--stack-latch",action="store_true",
                          help="check the common stack latch epochs and coherence lines")
    args = parser.parse_args()
    rows = collect() if args.capture else json.loads(args.replay.read_bytes())
    profile = "isolated-latch" if args.isolated_latch else "placed-notification"
    if args.stack_latch:
        profile = "stack-latch"
    report = check_epochs(rows, profile)
    if args.capture:
        entries = [f"  {json.dumps(key)}: {json.dumps(rows[key], sort_keys=True)}"
                   for key in sorted(rows, key=int)]
        args.capture.write_text("{\n" + ",\n".join(entries) + "\n}\n")
    for key, info in report.items():
        print(f"{key}: within notification core={info['within_core']}, "
              f"eligible private CPUs in domain={len(info['private_cpus'])}")


if __name__ == "__main__":
    main()
