"""Check the join-before-response order in a symbolized local candidate ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from check_recipient_completion_order import Routine, output, require


def check(image):
    names = {name: (int(pc, 16), int(size, 16)) for pc, size, name in re.findall(
        r"^(\w+) (\w+) [tT] (.*)$", output("nm", "-nSC", image), re.M)}
    reloc = {int(slot, 16): int(value, 16) for slot, value in re.findall(
        r"^(\w+)\s+\w+ R_X86_64_RELATIVE\s+(\w+)$", output("readelf", "-Wr", image), re.M)}

    def symbol(fragment):
        found = [value for name, value in names.items() if fragment in name]
        require(len(found) == 1, f"ambiguous or missing {fragment}")
        return found[0]

    def routine(fragment):
        return Routine(image, *symbol(fragment))

    def call(body, fragment):
        target = symbol(fragment)[0]
        found = []
        for pc, (op, args) in body.code.items():
            if op != "call":
                continue
            slot = re.search(r"# ([0-9a-f]+) ", args)
            if args.startswith("*"):
                to = reloc.get(int(slot[1], 16)) if slot else None
            else:
                to = int(args.split()[0], 16)
            if to == target:
                found.append(pc)
        require(len(found) == 1, f"missing unique call to {fragment}")
        return found[0]

    def dominates(body, start, point, end):
        require(body.reaches(start, end) and not body.reaches(start, end, point),
                f"candidate control flow bypasses {point:x}")

    joined = "supervised_model::Joined as confined_boundary::composition::Handler>::invoke"
    serve = routine(">>::serve::<confined_nitro::protocol::supervised_model::Joined,")
    invoke, respond = call(serve, joined), call(serve, "confined_boundary::confirmed::respond::<")
    dominates(serve, serve.entry, invoke, respond)
    responder = routine("confined_boundary::confirmed::respond::<")
    send = call(responder, "confined_boundary::issued::send_response::<")
    write = call(responder, "confined_boundary::effects::write_frame::<confined_boundary::stream::Checked<confined_nitro::protocol::StreamIo<confined_nitro::protocol::response_release::ResponseStream")
    dominates(responder, responder.entry, send, write)
    handler = routine(joined)
    sample = call(handler, "supervised_model::AtCutoff as confined_boundary::composition::Handler>::invoke")
    finish = call(handler, "supervised_model::Joined>::finish")
    require(handler.reaches(handler.entry, sample), "unreachable sample")
    returns = [pc for pc, (op, _) in handler.code.items() if op == "ret" and handler.reaches(sample, pc)]
    require(returns, "sample cannot return to codec")
    for pc in returns:
        dominates(handler, sample, finish, pc)

    body = routine("supervised_model::Joined>::finish")
    join = call(body, "std::thread::lifecycle::JoinInner<()>>::join")
    # Check the Option<JoinHandle> take and present successor in this layout.
    present = body.instruction(0x11b, "mov", "%rax,(%rsp)")
    body.instruction(0x10a, "mov", "0x20(%rbx),%rax")
    body.instruction(0x10e, "movq", "$0x0,0x20(%rbx)")
    body.instruction(0x116, "test", "%rax,%rax")
    branch = body.instruction(0x119, "je", "")
    require(present in body.edges[branch], "missing handle-present fallthrough")
    returns = [pc for pc, (op, _) in body.code.items() if op == "ret"]
    require(len(returns) == 1, "unexpected finish returns")
    dominates(body, present, join, returns[0])
    return {"elf_sha256": hashlib.sha256(image.read_bytes()).hexdigest(),
            "serve_handler_call": hex(invoke), "respond_call": hex(respond),
            "response_seal_call": hex(send), "response_write_call": hex(write),
            "sample_call": hex(sample), "finish_call": hex(finish), "worker_join_call": hex(join)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    print(json.dumps(check(cli.parse_args().elf), indent=2))
