"""Build inputs for a separately enrolled runtime-class census, preserving archived helpers."""
import argparse
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[1]


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"unexpected original census source at {old!r}")
    return source.replace(old, new)


def stage(destination):
    destination.mkdir(exist_ok=True)
    probe = (BASE / "preauth-census/probe.c").read_text()
    probe = replace_once(probe, "static int path_eq(", (HERE / "observe.h").read_text() + "\nstatic int path_eq(")
    probe = replace_once(probe, "if(at_target){", "if(at_target){\n                    if(!worker_class(s)) return SITE;")
    probe = replace_once(probe, 'memcpy(p,"PCS1",4);', 'if(result){ p[5]=0; memset(p+12,0,4); }\n    memcpy(p,"WRC1",4);')
    (destination / "probe.c").write_text(probe)
    rust = (ROOT / "tee/nitro/examples/preauth-census.rs").read_text()
    for old, new in (('b"PCS1"', 'b"WRC1"'), ('b"V3CR0001"', 'b"V3WR0001"'),
                     ('fv-zdr/preauth-census/v1', 'fv-zdr/worker-runtime-census/v1')):
        if old not in rust:
            raise ValueError("missing census protocol binding")
        rust = rust.replace(old, new)
    rust = replace_once(rust, '|| inner[5] != 0\n        || inner[12..16] != [0; 4]', '''|| (inner[4] == 0 && (inner[5] != 1 || inner[12] > 11 || inner[13] > 4
            || inner[14] > 127 || inner[15] > 3))
        || (inner[4] != 0 && (inner[5] != 0 || inner[12..16] != [0; 4]))''')
    rust = replace_once(rust, "r[4] = 0;", "r[4] = 0;\n        r[5] = 1;")
    rust = replace_once(rust, "(4, 2),", "(4, 2), (5, 0), (12, 12), (13, 5), (14, 128), (15, 4),")
    (destination / "preauth-census.rs").write_text(rust)
    host = (BASE / "startup_census.py").read_text()
    # The trusted enrollment manifest lives next to this separately staged driver.
    pinned = (HERE / "guest-image.json").read_bytes()
    (destination / "pinned-worker-guest.json").write_bytes(pinned)
    host = replace_once(host, 'PIN=HERE/"startup-census-fixture"/"guest-image.json"',
                        'PIN=HERE/"pinned-worker-guest.json"\n'
                        f'if sha256(PIN.read_bytes()).hexdigest() != "{sha256(pinned).hexdigest()}":\n'
                        '    raise ValueError("different runtime census enrollment")')
    host = host.replace('V3CR0001', 'V3WR0001').replace('b"PCS1"', 'b"WRC1"')
    host = replace_once(host, '    return STATUS[report[8]]',
                        '    classes(report[13:])\n    return STATUS[report[8]]')
    host = replace_once(host, '    return dict(events=count,',
                        '    return dict(runtime=classes(inner),events=count,')
    host = replace_once(host, 'from collections import Counter',
                        'from collections import Counter\nfrom worker_class_report import classes')
    (destination / "worker_class_report.py").write_text((HERE / "report.py").read_text())
    (destination / "runtime_host.py").write_text(host)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    stage(parser.parse_args().destination)
