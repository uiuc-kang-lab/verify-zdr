#!/usr/bin/env python3
"""Check the revised native request cut against the stock article and optionally its observed wire."""
import argparse
import hashlib
import importlib.util
from importlib.metadata import version
import json
from pathlib import Path
import subprocess
import sys
import tempfile

STOCK = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REVISED = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
HANDOFF = "proof/model-decoder/client_transport_handoff_evidence.json"
SEAL = "proof/model-decoder/client_request_seal_evidence.json"
WRITERS = "proof/receipt-native-cuts/check.py"
RECEIPT = "proof/receipt-native-cuts/evidence.json"
LOCAL = "proof/v2-arm64/local-receipt.json"
PINS = {SEAL: "b8db9284f91820c903d97b022c660e430a4e799827dfafb68ce150ae5302055f",
        HANDOFF: "1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd",
        WRITERS: "4cd8331c281e720a033bc9e18c95c63ec350b726ea312ed3b2abbf6850551a3a",
        RECEIPT: "543e7d09a95843d4f5ac927e5d3dc2839cbc2f6ee4b349af56fcba286b517810",
        LOCAL: "436d4357e6195c734e6f06cb6f8de27d6bd4eead6d0bbec1f7392283b611fd32"}
RELOCATIONS = {
    "client_transport_handoff.py": {"0x571354": "0x571374"},
    "client_transport_handoff_cli.py": {"0x542FC4": "0x542FE8", "0x535538": "0x53555C", "0x575AD4": "0x575AF4"},
    "client_transport_handoff_io.py": {},
    "client_response_open.py": {"0x5f0d50": "0x5f0d70"},
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(test, message):
    if not test:
        raise ValueError(message)

def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def rewrite(source, changes):
    for before, after in changes.items():
        require(source.count(before) == 1, "changed address anchor " + before)
        source = source.replace(before, after)
    return source

def pinned_sources(root, stock, revised):
    for name, expected in PINS.items():
        require(sha((root/name).read_bytes()) == expected, "different parent " + name)
    handoff = json.loads((root/HANDOFF).read_bytes())
    writers = load(root/WRITERS, "receipt_writers")
    require(writers.ROOT == root, "run from repository root")
    require(sha(writers.PRIOR.read_bytes()) == writers.PINS[writers.PRIOR], "different native writer parent")
    old = json.loads(writers.PRIOR.read_bytes())
    local = json.loads((root/LOCAL).read_bytes())
    for sources in (old["source_inputs_sha256"], handoff["source_sha256"], local["source_sha256"]):
        for name, expected in sources.items():
            require(sha((root/name).read_bytes()) == expected, "different source " + name)
    require(sha(stock.read_bytes()) == STOCK == handoff["client_elf_sha256"] and
            sha(revised.read_bytes()) == REVISED == local["client_sha256"], "different selected ELF")
    require(version("triton-library") == handoff["triton"], "different Triton version")
    return handoff, writers, local

def staged(root, directory, writers):
    lower = writers.stage(directory)
    prior = json.loads((root/RECEIPT).read_bytes())
    require(lower == prior["relocated_verifiers_sha256"], "changed lower solver inputs")
    # Retarget the ROM callback's memcpy range to the actual linked symbol.
    # Its inherited module uses adjacent nsm-issuer and signature_range inputs.
    birth = directory/"client-approval"
    birth.unlink()  # the parent stager creates a symlink in this temp dir
    birth.mkdir()
    (birth/"signature_range.py").symlink_to(root/"proof/client-approval/signature_range.py")
    (directory/"nsm-issuer").symlink_to(root/"proof/nsm-issuer", target_is_directory=True)
    src = (root/"proof/client-approval/approval.py").read_text()
    anchored = "0x56C2F0 <= self.steps[-1] < 0x56C2F0 + 396"
    src = rewrite(src,{anchored: anchored.replace("0x56C2F0","0x56C310")})
    (birth/"approval.py").write_text(src)
    hashes = {"approval.py": sha(src.encode())}
    for name, changes in RELOCATIONS.items():
        src = rewrite((root/"proof/model-decoder"/name).read_text(), changes)
        (directory/"model-decoder"/name).write_text(src)
        hashes[name] = sha(src.encode())
    return {**lower, **hashes}

def revised_cases(image, parent, directory, decoder):
    sys.path[:0] = [str(directory/"model-decoder"), str(decoder)]
    from client_transport_handoff import path, copy_step
    from client_transport_handoff_cli import cli
    from client_transport_handoff_io import cursor, setup
    checks = {}
    for name, original in parent["cuts"].items():
        family, *args = name.split("/")
        if family == "cli":
            current = cli(image, args[0])
        elif family == "request":
            current = path(image, args[0])
        elif family == "copy":
            current = copy_step(image, args[0], bool(int(args[1])))
        elif family == "setup" and args[0] in {"request_body", "response_header"}:
            current = setup(image, args[0])
        elif family in {"request_header", "request_body"}:
            mode, event, callbacks = args
            current = cursor(image, family, event, mode, callbacks)
        else:
            continue
        require(current["obligations"] > 0 and set(current["unsat_batches"]) == {"Z3","Bitwuzla"}
                and min(current["unsat_batches"].values()) > 0, "missing proof family " + name)
        require(current.get("ordinary_calls") == original.get("ordinary_calls"), "changed helper assumptions")
        checks[name] = current
    require(len(checks) == 47, "incomplete request proof families")
    return checks

def native_symbols(elf):
    result = {}
    for row in subprocess.check_output(["nm", "-nS", elf], text=True).splitlines():
        fields = row.split(maxsplit=3)
        if len(fields) == 4 and fields[2] in {"T", "t"}:
            result[fields[3]] = (int(fields[0],16), int(fields[1],16))
    return result

def provider_images(root, stock, revised, segment):
    # This is an exact comparison at the named proof interfaces. A changed
    # instruction range cannot inherit the original numerical proof by hash.
    receipts = json.loads((root/SEAL).read_bytes())
    require(receipts["client_elf_sha256"] == STOCK, "different seal proof image")
    binaries = [stock.read_bytes(), revised.read_bytes()]
    symbols = [native_symbols(stock), native_symbols(revised)]
    matches, changed = {}, []
    for name, old in receipts["symbols"].items():
        resolved = [table[old["symbol"]] for table in symbols]
        require(resolved[0] == (int(old["pc"],16), old["bytes"]), "unresolved stock seal component")
        ranges = [segment(data,pc,n) for data,(pc,n) in zip(binaries,resolved,strict=True)]
        require(sha(ranges[0]) == old["sha256"], "different stock instructions in " + name)
        if ranges[0] == ranges[1]:
            matches[name] = {"stock_pc":hex(resolved[0][0]), "revised_pc":hex(resolved[1][0]),
                             "sha256":old["sha256"], "bytes":old["bytes"]}
        else:
            changed.append(name)
    require(set(changed) == {"client_writer_seal", "client_snow_encrypt", "client_detached_encrypt",
                              "client_stream_apply"}, "different provider inventory")
    return {"identical_instruction_ranges":matches, "remaining_ranges":sorted(changed)}

def observed(root, archive, local):
    collector = load(root/"proof/v2-arm64/local_receipt.py", "archived_collector")
    data = archive.read_bytes()
    require(sha(data) == local["archive_sha256"], "different captured connection")
    trace = json.loads(data)
    payloads = trace["payloads"]
    names = [row["name"] for row in trace["phases"]]
    require(names == list(collector.observer.PHASE_NAMES) and
            trace["child_ownership_before_forwarding"] == local["child_ownership_before_forwarding"],
            "different collector checks")
    frames = []
    for name, field, direction in zip(names,collector.observer.PAYLOAD_FIELDS,collector.sessions.DIRECTIONS,strict=True):
        body = bytes.fromhex(payloads[field])
        require(len(body) == local["phase_lengths"][name] and sha(body) == local["payload_sha256"][field],
                "different " + name)
        frames.append({"phase":name, "direction":direction, "wire_hex":(len(body).to_bytes(4,"big")+body).hex()})
    replay = collector.tcp.replay(trace["tcp"], frames)
    require(replay["total_calls"] == local["observer_socket_returns"] and
            trace["tcp"]["calls_and_public_bytes_sha256"] == local["calls_and_public_bytes_sha256"],
            "different ordered observer returns")
    request = names.index("request")
    n = len(bytes.fromhex(payloads["request_ciphertext"]))
    require(n == 25 + 8 + len(local["public_prompt"].encode()) == 47, "unexpected request size")
    return {"archive_sha256":sha(data), "client_sha256":local["client_sha256"],
            "replayed_observer_calls":replay["total_calls"],
            "checked_child_socket_before_forwarding":trace["child_ownership_before_forwarding"],
            "phase":replay["phases"][request], "header_hex":n.to_bytes(4,"big").hex(),
            "request_ciphertext_sha256":sha(bytes.fromhex(payloads["request_ciphertext"])),
            "request_frame_sha256":sha(bytes.fromhex(frames[request]["wire_hex"])),
            "offer_sha256":local["payload_sha256"]["offer"],
            "first_sha256":local["payload_sha256"]["first_flight"], "second_sha256":local["payload_sha256"]["second_flight"]}

def check(root, stock, revised, archive):
    handoff, writers, local = pinned_sources(root, stock, revised)
    image = revised.read_bytes()
    linked = writers.callsites(revised, image)["linked_calls"]
    require(linked["0x38aa98"] == "0x389ff4" and linked["0x38a104"] == "0x383ef8", "different CLI path")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        transformed = staged(root, stage, writers)
        cases = revised_cases(image, handoff, stage, root/"proof/model-decoder")
    result = {"schema":"fv-zdr-arm64-client-request-handoff/v1", "stock_elf_sha256":STOCK,
              "stock_handoff_sha256":PINS[HANDOFF], "revised_elf_sha256":REVISED, "reference_inputs_sha256":PINS,
              "linked_main_to_request":[linked["0x38aa98"],linked["0x38a104"]], "checked_source_sha256":transformed,
              "request_cases":cases, "triton":handoff["triton"]}
    result["checker_sha256"] = sha(Path(__file__).read_bytes())
    result["provider_instruction_ranges"] = provider_images(root, stock, revised, writers.segment)
    if archive is not None:
        result["public_observer_request"] = observed(root, archive, local)
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(Path.cwd(),args.stock,args.revised,args.archive), sort_keys=True, indent=2))
