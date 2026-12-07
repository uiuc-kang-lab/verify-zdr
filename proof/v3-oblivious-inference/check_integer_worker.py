"""Compare the reserved worker's native inference functions with the audited integer service."""
import argparse
from pathlib import Path
import re

from check_cache import instructions
from check_div_value import check as check_value
from check_service_div import SERVICE
from check_separate_deadlines import SERVICE as DISPATCH_SERVICE
from check_sqrt import output
from check_wire import check_codecs
from check_wipe import block
from compare_response_decoder import Image
from standby_worker import DISPATCH_WORKER, INTEGER_WORKER


SERVICE_CRATE = "Cs3HVKaPjZC9Q_18confined_inference"
WORKER_CRATE = "Cs8kPanMtP30M_18confined_inference"


def references_match(left, right):
    if left == right:
        return True
    if left is None or right is None or left[0] != right[0]:
        return False
    if left[0] in ("function", "function slot"):
        return left[1].replace(SERVICE_CRATE, WORKER_CRATE) == right[1]
    if left[0] == "location":
        return left[1] == b"/build/source/" + right[1] and left[2:] == right[2:]
    return False


def compare(service, worker):
    sites = set()
    pairs = set()
    names = [name for name in service.functions if "7v3_wire8evaluate" not in name]
    if len(names) != 15:
        raise ValueError("unexpected native inference inventory")
    for name in names:
        other = name.replace(SERVICE_CRATE, WORKER_CRATE)
        left = service.instructions(name)
        right = worker.instructions(other)
        if len(left) != len(right):
            raise ValueError(f"different function length in {other}")
        for a, b in zip(left, right):
            if a[:-1] != b[:-1] or not references_match(a[-1], b[-1]):
                raise ValueError(f"different instruction in {other} at {a[0]:x}")
            sites.add(service.entries[name] + a[0])
            if (name, a[0]) in service.references:
                pairs.add((service.references[name, a[0]], worker.references[other, b[0]]))
    if any(len({p[column] for p in pairs}) != len(pairs) for column in (0, 1)):
        raise ValueError("inconsistent static address mapping")
    for name, size in (("memcpy", 50), ("memset", 196)):
        if service.primitive(name, size) != worker.primitive(name, size):
            raise ValueError(f"different linked {name}")
    print(f"{len(names)} inference symbols, {len(sites)} distinct instruction sites, "
          f"{len(pairs)} corresponding static references")


def check(service_path, worker_path, z3, dispatch_service=False):
    worker = Image(worker_path, DISPATCH_WORKER if dispatch_service else INTEGER_WORKER)
    service = Image(service_path, DISPATCH_SERVICE if dispatch_service else SERVICE)
    compare(service, worker)
    standby = instructions(worker_path, worker.names[0xcde0], "t")
    if dispatch_service:
        reader, evaluator_pc = 0xe230, 0xe180
        block(standby, 0xd86d, "mov $0x41c,%edx\nmov %rbx,%rsi\ncall e230")
        block(standby, 0xd92b, "mov $0x25180,%edx\nmov $0x41c,%r8d\nmov 0xb8(%rsp),%rsi\n"
              "mov %rbx,%r9\npush %rax\npush $0x10\ncall e180")
        sites = ((0xe1c7, 0x565ba8), (0xe1e8, 0x565b18), (0xe211, 0x565e30))
    else:
        reader, evaluator_pc = 0xe200, 0xe160
        block(standby, 0xd867, "mov $0x41c,%edx\nmov %rbx,%rsi\ncall e200\ntest %rax,%rax\nje d8fd")
        block(standby, 0xd925, "mov $0x25180,%edx\nmov 0xb8(%rsp),%rsi\nmov %rbx,%r8\ncall e160")
        sites = ((0xe19d, 0x563ba8), (0xe1bd, 0x563b18), (0xe1e2, 0x563e30))
        check_codecs(worker_path)
    if "18default_read_exact" not in worker.names[reader] or "7v3_wire8evaluate" not in worker.names[evaluator_pc]:
        raise ValueError("different standby reader or evaluator")
    evaluator = instructions(worker_path, worker.names[evaluator_pc], "t")
    for (pc, slot), suffix in zip(sites, ("14decode_request", "9v3_decode8generate", "12encode_reply")):
        end, asm = evaluator[pc]
        if asm != f"call *{slot-end:#x}(%rip)" or not worker.names[worker.slots[slot]].endswith(suffix):
            raise ValueError("different evaluator target")
    for line in output("objdump", "-dw", worker_path).splitlines():
        fields = line.split("\t")
        if len(fields) == 3 and re.match(r"(?:v?div(?:ss|sd|ps|pd|sh|ph)|fi?div\w*)\b", fields[2]):
            raise ValueError(f"hardware floating-point division in worker: {fields[2]}")
    check_value(worker_path, z3)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("service", "worker", "z3"):
        cli.add_argument(arg, type=Path)
    cli.add_argument("--dispatch-service", action="store_true", help="compare the borrowed-records worker with the split-deadline service")
    args = cli.parse_args()
    check(args.service, args.worker, args.z3, args.dispatch_service)
