"""Check the installed x86 parent's Nitro release routine and its slot-free gate."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import zlib

from device_reply import reply_paths

KERNEL = "fce896c2513343efba5cb5ca6d4d2dde8f76d23b6abd7fd7e2a2acbc59d95eb6"
BASE = 0xffffffff81000000


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build_id(notes):
    pos = 0
    while pos < len(notes):
        namesz, descsz, kind = struct.unpack_from("<III", notes, pos)
        pos += 12
        name = notes[pos:pos+namesz]
        pos += (namesz + 3) & ~3
        desc = notes[pos:pos+descsz]
        pos += (descsz + 3) & ~3
        if name == b"GNU\0" and kind == 3:
            return desc.hex()
    raise ValueError("missing GNU build ID")


def analyze(code):
    addresses = list(code)
    fall = dict(zip(addresses, addresses[1:]))
    def exact(pc, op):
        require(code[pc] == op, f"instruction at {pc:x} differs")
    # Offsets from the linked .text base. Both requests take the slot value from
    # the enclave object at rbp+0x90 into distinct eight-byte request buffers.
    for start, expected in (
        (0xbabe6a, ["mov rdi,QWORD PTR [rsp+0x10]", "mov r9d,0x48",
                    "mov rax,QWORD PTR [rbp+0x90]", "lea r8,[rsp+0x40]", "mov ecx,0x8",
                    "lea rdx,[rsp+0x20]", "mov esi,0x3", "mov QWORD PTR [rsp+0x20],rax"]),
        (0xbabf4e, ["mov rdi,QWORD PTR [rsp+0x10]", "lea r8,[rsp+0x40]",
                    "mov rax,QWORD PTR [rbp+0x90]", "mov ecx,0x8", "lea rdx,[rsp+0x28]",
                    "mov esi,0x5", "mov QWORD PTR [rsp+0x28],rax"]),
    ):
        pc = start
        for op in [*expected, "call 0xffffffff81ba4c40", "mov r12d,eax", "test eax,eax"]:
            exact(pc, op)
            pc = fall[pc]
    stop, free, remove, pins = 0xbabe95, 0xbabf73, 0xbac0f6, 0xbac10c
    require([pc for pc, op in code.items() if op == "call 0xffffffff81ba4c40"] == [stop, free],
            "unexpected retry call sites")
    require([pc for pc, op in code.items() if op == "call 0xffffffff81bab8f0"] == [remove],
            "ambiguous direct cleanup site")
    exact(remove, "call 0xffffffff81bab8f0")
    exact(pins, "call 0xffffffff81bab0f0")
    exact(0xbabe9f, "js 0xffffffff81bac2e8")
    exact(0xbabf7d, "js 0xffffffff81bac293")
    exact(0xbac2da, "test cl,cl")
    exact(0xbac2dc, "je 0xffffffff81bac34b")
    exact(0xbac02a, "cmp BYTE PTR [rsp+0x8],0x0")
    exact(0xbac02f, "je 0xffffffff81bac11c")
    exact(0xbac2d6, "mov BYTE PTR [rsp+0x8],cl")
    exact(0xbac2de, "mov BYTE PTR [rsp+0x8],0x0")
    exact(0xbabf83, "mov BYTE PTR [rsp+0x8],0x1")
    require([pc for pc, op in code.items() if re.match(r"mov (?:BYTE|QWORD) PTR \[rsp\+0x8\],", op)]
            == [0xbabdb8, 0xbabec1, 0xbabf83, 0xbac2d6, 0xbac2de], "flag slot writes")
    # Explore both outcomes of ordinary branches, including returns from the
    # WARN trap. Summarized calls preserve the caller's private flag slot.
    # A zero cl on the WARN branch was just copied to that slot.
    todo = [(addresses[0], False, None, None)]
    seen = set()
    reached = set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        pc, stopped, free_result, flag = state
        op = code[pc]
        if pc == stop:
            stopped = True
        if pc == free:
            require(stopped, "slot free before stop request")
            free_result = "awaiting sign test"
        if pc in (remove, pins):
            require(free_result == "success", "cleanup without successful slot free")
            reached.add(pc)
        if pc in (0xbabdb8, 0xbabf83):
            flag = 1
        elif pc in (0xbabec1, 0xbac2d6):
            flag = None
        elif pc == 0xbac2de:
            flag = 0
        if op in ("jmp 0xffffffff81e9ac70", "call 0xffffffff81e8b2f0"):
            continue
        if op.startswith("j"):
            branch, dest = op.split()
            target = int(dest, 16) - BASE
            require(target in code, "unknown jump")
            if pc == 0xbabf7d:
                require(free_result == "awaiting sign test", "untested slot-free result")
                todo.append((target, stopped, "failure", flag))
                todo.append((fall[pc], stopped, "success", flag))
                continue
            if branch != "jmp" and not (pc == 0xbac02f and flag == 0):
                todo.append((fall[pc], stopped, free_result, flag))
            if pc == 0xbac02f and flag == 1:
                continue
            if pc == 0xbac2dc:
                flag = 0
            pc = target
        else:
            pc = fall[pc]
        todo.append((pc, stopped, free_result, flag))
    require(reached == {remove, pins}, "unreachable cleanup call")
    return len(seen)


def disassemble(path, start, end):
    asm = subprocess.check_output(["objdump", "-d", "-Mintel", "--no-show-raw-insn",
                                   f"--start-address={BASE+start:#x}", f"--stop-address={BASE+end:#x}",
                                   path], text=True)
    code = {}
    for line in asm.splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s+(.+)", line.partition("#")[0].rstrip())
        if match:
            code[int(match[1], 16)-BASE] = " ".join(match[2].split())
    return code


def retry_results(code):
    # Abstract the latest ne_do_request return by its sign. Ordinary calls
    # preserve r13 under the ABI. Overapproximate every conditional branch.
    fall = dict(zip(code, list(code)[1:]))
    require(code[0xba4caf] == "call 0xffffffff81ba4820" and
            code[0xba4cb4] == "mov r13d,eax" and code[0xba4cdc] == "mov r13d,0xfffffe00" and
            code[0xba4ce6] == "mov eax,r13d", "retry data path")
    for pc, expected in {0xba4c47:"mov r15,rdx", 0xba4c4c:"mov r14,rcx", 0xba4c53:"mov r12d,esi",
                         0xba4c57:"mov rbp,r9", 0xba4c5b:"mov rbx,rdi", 0xba4c69:"mov QWORD PTR [rsp],r8",
                         0xba4c9c:"mov r8,QWORD PTR [rsp]", 0xba4ca0:"mov r9,rbp", 0xba4ca3:"mov rcx,r14",
                         0xba4ca6:"mov rdx,r15", 0xba4ca9:"mov esi,r12d", 0xba4cac:"mov rdi,rbx"}.items():
        require(code[pc] == expected, "retry request arguments")
    writes = [pc for pc, op in code.items() if op.startswith(("mov r13", "pop r13"))]
    require(writes == [0xba4cb4, 0xba4cdc, 0xba4ced], "retry status writes")
    pending = [(min(code), None, None, None)]
    seen = set()
    results = set()
    while pending:
        state = pending.pop()
        if state in seen:
            continue
        seen.add(state)
        pc, last, saved, eax = state
        op = code[pc]
        if pc == 0xba4caf:
            for sign in ("negative", "nonnegative"):
                pending.append((fall[pc], sign, saved, sign))
            continue
        if pc == 0xba4cb4:
            saved = eax
        elif pc == 0xba4cdc:
            saved = "negative"
        elif pc == 0xba4ce6:
            eax = saved
        elif op.startswith("call "):
            eax = None
        if op == "jmp 0xffffffff81e9ac70":
            require(eax is not None and last is not None and (eax == "negative" or eax == last),
                    "retry manufactured success")
            results.add((last, eax))
            continue
        if op.startswith("j"):
            branch, target = op.split()
            pending.append((int(target, 16)-BASE, last, saved, eax))
            if branch == "jmp":
                continue
        pending.append((fall[pc], last, saved, eax))
    require(("nonnegative", "nonnegative") in results and ("negative", "negative") in results,
            "missing retry return paths")
    return len(seen)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("bzimage", "system_map", "kernel_notes"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    image = args.bzimage.read_bytes()
    require(digest(image) == KERNEL, "different parent kernel")
    elf = zlib.decompressobj(31).decompress(image[17100:])
    map_data = args.system_map.read_bytes()
    names = {s[2]: int(s[0], 16) for line in map_data.splitlines() if len(s := line.split()) == 3}
    symbols = {"ne_enclave_release": 0xbabbd0, "ne_do_request_retry": 0xba4c40,
               "ne_enclave_remove_all_mem_region_entries": 0xbab8f0, "ne_release_device_pins.isra.0": 0xbab0f0,
               "memcpy_toio": 0x97c740, "iowrite32": 0x940cf0, "memcpy_fromio": 0x97c680,
               "mutex_lock": 0xe93360, "mutex_unlock": 0xe91790, "ne_do_request": 0xba4820, "ne_enclave_fops": 0x10c81a0, "__x86_return_thunk": 0xe9ac70, "__stack_chk_fail": 0xe8b2f0}
    require(all(names[name.encode()] == BASE + offset for name, offset in symbols.items()), "symbol addresses")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "kernel"
        path.write_bytes(elf)
        notes = Path(tmp) / "notes"
        subprocess.run(["objcopy", "-O", "binary", "--only-section=.notes", path, notes], check=True)
        identity = build_id(notes.read_bytes())
        require(identity == build_id(args.kernel_notes.read_bytes()), "running kernel build ID")
        code = disassemble(path, 0xbabbd0, 0xbac380)
        request = disassemble(path, 0xba4820, 0xba4c24)
        retry = disassemble(path, 0xba4c40, 0xba4d2c)
    for offset, message in ((0x1704928, b"Error in enclave stop [rc=%d]"),
                            (0x17651e7, b"Error in slot free [rc=%d]")):
        require(elf[offset:].startswith(message), "different device operation diagnostic")
    require(struct.unpack_from("<Q", elf, 0x12c8218)[0] == BASE + symbols["ne_enclave_release"],
            "file operations release pointer")
    request_states = reply_paths(request)
    reply_mutations = {"skip_request_payload": (0xba48a5, "jmp 0xffffffff81ba48cf"),
                       "accept_timeout": (0xba49e4, "mov r14d,0x0"),
                       "accept_negative_reply": (0xba4a2c, "jmp 0xffffffff81ba4928")}
    for name, (pc, replacement) in reply_mutations.items():
        try:
            reply_paths({**request, pc: replacement})
        except ValueError as exc:
            require(str(exc) in ("unordered MMIO transfer", "success without nonnegative reply"), name)
        else:
            raise ValueError("accepted " + name)
    retry_states = retry_results(retry)
    states = analyze(code)
    mutations = {"bypass_stop": (0xbabe65, "jmp 0xffffffff81babea5"),
                 "bypass_free": (0xbabf39, "jmp 0xffffffff81babf83"),
                 "cleanup_after_free_failure": (0xbac2e3, "jmp 0xffffffff81bac0f1")}
    # A jump straight to the success fallthrough bypasses result classification.
    for name, (pc, replacement) in mutations.items():
        try:
            analyze({**code, pc: replacement})
        except ValueError as exc:
            require(str(exc) in ("slot free before stop request", "cleanup without successful slot free"), name)
        else:
            raise ValueError("accepted " + name)
    print(json.dumps(dict(kernel_sha256=KERNEL, elf_sha256=digest(elf), build_id=identity,
                          system_map_sha256=digest(map_data), symbols=symbols, cfg_states=states, retry_cfg_states=retry_states,
                          request_cfg_states=request_states, rejected=sorted({**mutations, **reply_mutations})), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
