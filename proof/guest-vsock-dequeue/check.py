#!/usr/bin/env python3
"""Replay the guest's queue operations on the pinned ARM64 Image."""

import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys
import tarfile
import tomllib

HERE = Path(__file__).resolve().parent
EXIT = "proof/guest-worker-exit-mm/evidence.json"
PAGE = "proof/guest-worker-present-pte/evidence.json"
PARENTS = {EXIT: "486504612744cd1441451ba01b48ecb4ac4834a3531d25c90e16c3682030acb9",
           PAGE: "8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d"}
SOURCE = ["tee/Cargo.lock", "tee/nitro/src/bin/service.rs", "tee/nitro/src/bin/client.rs",
          "tee/nitro/src/bin/relay.rs", "tee/nitro/src/protocol.rs"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transport(root, crate):
    from image import require
    lock = tomllib.loads((root / SOURCE[0]).read_text())
    [item] = [p for p in lock["package"] if p["name"] == "vsock"]
    require(item["version"] == "0.5.5" and item["checksum"] == digest(crate), "different vsock crate")
    with tarfile.open(crate) as archive:
        data = archive.extractfile("vsock-0.5.5/src/lib.rs").read()
    code = data.decode()
    require("let socket = new_socket(SockType::Stream)?;" in code and
            "impl Read for &VsockStream {\n    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {\n"
            "        Ok(recv(self.socket.as_raw_fd(), buf, MsgFlags::empty())?)" in code, "different read API")
    server = (root / SOURCE[1]).read_text()
    require("vsock::VsockListener::bind_with_cid_port(libc::VMADDR_CID_ANY, PORT)?" in server
            and "let (mut stream, _) = listener.accept()?;" in server
            and "protocol::serve_model(&mut stream" in server
            and "io_step(self.0.read(bytes))" in (root / SOURCE[4]).read_text()
            and "TcpStream::connect(&args[2])?" in (root / SOURCE[2]).read_text(),
            "different guest/client transport")
    return {"version": item["version"], "crate_sha256": item["checksum"],
            "lib_rs_sha256": hashlib.sha256(data).hexdigest(), "guest_read_flags": 0}


def linkage(img):
    from image import require
    img.block(0x92E44C, """
        adrp x21, #0x9e3000
        add x21, x21, #0xf38
        mov x19, x1
        add x0, x21, #0xf8
        mov x1, #0
        call __vsock_core_init""")
    img.block(0x6F71F8, "str x23, [x22, #0x818]")
    img.block(0x6F719C, "mov x23, x0")
    img.block(0x6F71B8, "adrp x22, #0xcc4000")
    table = 0x9E3000 + 0xF38 + 0xF8
    require(img.u64(table + 0x48) == img.base + img.symbol("virtio_transport_stream_dequeue")
            and img.u64(table + 0x58) == img.base + img.symbol("virtio_transport_stream_has_data"),
            "different guest transport operation")
    img.block(0x6F5EF0, """
        ldr x4, [x24, #0x818]
        mov w3, w21
        sub x2, x23, x27
        mov x1, x25
        mov x0, x19
        ldr x4, [x4, #0x48]
        blr x4""")
    img.block(0x6FA7F4, "cmp w0, #5\nb.eq #0x6faa10")
    img.block(0x6F5D48, """
        and w28, w21, #1
        tbnz w21, #0, #0x6f5fdc
        ldrb w0, [x19, #0x252]
        cmp x23, #0
        and w0, w0, #1
        csinc w0, w0, wzr, ne
        cbnz w0, #0x6f5d0c""")
    img.block(0x6F5D0C, """
        mov x0, x19
        add x20, x20, #0xd90
        call release_sock
        mov w0, w28""")
    img.block(0x6F5D74, "adrp x24, #0xcc4000")
    img.block(0x6F5DF0, """
        ldr x1, [x24, #0x818]
        mov x0, x19
        ldr x1, [x1, #0x58]
        blr x1
        mov x2, x0
        cbnz x0, #0x6f5eb8
        ldr w0, [x19, #0x214]
        cbnz w0, #0x6f5fc4
        ldrb w0, [x19, #0x252]
        tbnz w0, #0, #0x6f5fc4
        ldr w0, [x19, #0x47c]
        tbnz w0, #1, #0x6f5fc4""")
    symbols = ["virtio_vsock_init", "__vsock_core_init", "vsock_stream_recvmsg", "virtio_transport_recv_pkt",
               "virtio_transport_stream_dequeue", "virtio_transport_stream_has_data", "_copy_to_iter"]
    return {"symbols": {name: hex(img.symbol(name)) for name in symbols}, "transport_table": hex(table),
            "recvmsg_dequeue_call": "0x6f5f08", "data_packet_op": 5,
            "local_receive_shutdown_before_has_data": "0x6f5d50", "has_data_call": "0x6f5dfc",
            "peer_shutdown_when_no_data": "0x6f5e18"}


def cases(img, solver):
    from packet_cut import dequeue, enqueue, entry, positive_return
    return {"append": [enqueue(img, solver, shape) for shape in ("empty", "one", "many")],
            "entry_instructions": entry(img, solver), "terminal_return_instructions": positive_return(img, solver),
            "dequeue": [dequeue(img, solver, order, singleton) for order in ("less", "equal", "more")
                        for singleton in (True, False)]}


def controls(img):
    from packet_cut import dequeue, enqueue, positive_return
    from triton import SOLVER
    from width import Counterexample
    from image import require
    solver = SOLVER.Z3
    # Substitute one instruction in the decoder view and require the indicated
    # original dataflow assertion to have an actual satisfiable counterexample.
    rows = [
        ("omit_tail_link", 0x6FAA8C, 0xD503201F, lambda: enqueue(img, solver, "many")),
        ("reverse_minimum", 0x6FABF8, int.from_bytes(img.at(0x6FABF8).bytes, "little") ^ 0x1000,
         lambda: dequeue(img, solver, "more", True)),
        ("ignore_packet_cursor", 0x6FAC20, 0xAA0903E0, lambda: dequeue(img, solver, "less", False)),
        ("omit_cursor_store", 0x6FAC70, 0xD503201F, lambda: dequeue(img, solver, "more", True)),
        ("leave_exhausted_head", 0x6FACAC, 0xD503201F, lambda: dequeue(img, solver, "equal", False)),
        ("return_zero_after_copy", 0x6FAD50, 0xAA1F03E0, lambda: positive_return(img, solver)),
    ]
    for name, pc, word, replay in rows:
        old = img.at(pc)
        [img.code[pc]] = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            replay()
        except Counterexample as err:
            require("counterexample" in str(err), name)
        else:
            raise ValueError("accepted semantic control " + name)
        finally:
            img.code[pc] = old
    return [name for name, *_ in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True, type=Path)
    parser.add_argument("--vsock-crate", required=True, type=Path)
    parser.add_argument("--source-root", type=Path, default=HERE.parents[1])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = args.source_root.resolve()
    if any(digest(root / name) != h for name, h in PARENTS.items()):
        raise ValueError("different kernel proof parent")
    exit_mm, pte = [json.loads((root / name).read_bytes()) for name in (EXIT, PAGE)]
    dependencies = {**pte["semantics_sha256"], "proof/guest-worker-present-pte/page.py": pte["article_sha256"]["page.py"]}
    if any(digest(root / name) != h for name, h in dependencies.items()):
        raise ValueError("different instruction semantics")
    sys.path.extend(str(root / "proof" / n) for n in ("guest-worker-exit-mm", "guest-worker-present-pte", "client-p384-order"))
    from image import Image, require
    from triton import SOLVER
    raw = args.kernel.read_bytes()
    kernel = hashlib.sha256(raw).hexdigest()
    require(kernel == exit_mm["kernel_sha256"] == pte["kernel_sha256"], "different guest Image")
    tools = {n: version(n) for n in ("capstone", "triton-library")}
    require(tools == pte["tools"], "different tools")
    img = Image(raw)
    native = cases(img, SOLVER.Z3)
    require(native == cases(img, SOLVER.BITWUZLA), "solver paths disagree")
    result = {"schema": "guest-vsock-dequeue-v1", "kernel_sha256": kernel,
              "kernel_banner": exit_mm["kernel_banner"], "parents_sha256": PARENTS,
              "semantics_sha256": dependencies, "source_sha256": {n: digest(root / n) for n in SOURCE},
              "article_sha256": {n: digest(HERE / n) for n in ("check.py", "packet_cut.py")},
              "profiles": {n: r["service_sha256"] for n, r in exit_mm["profiles"].items()},
              "tools": tools, "solvers": ["Z3", "Bitwuzla"], "transport": transport(root, args.vsock_crate),
              "linkage": linkage(img), "native": native, "controls": controls(img),
              "scope": {"receiver_local_guest_queue_only": True, "assumes_successful_copy_to_iter": True,
                        "assumes_valid_stable_objects_and_ordinary_locks": True,
                        "copy_and_link_validation_helpers_inlined": False, "client_tcp_kernel_covered": False,
                        "sender_commit_equals_receiver_backlog": False, "production_segmentation_law": None,
                        "empty_backlog_forces_eof": False, "positive_demand_limit": 2147483647}}
    if args.check:
        require(result == json.loads((HERE / "evidence.json").read_bytes()), "receipt differs")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
