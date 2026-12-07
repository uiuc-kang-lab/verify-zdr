"""Check the post-authentication role selection in the shared dispatcher client."""
import argparse
import json
import re
import signal
from pathlib import Path

from mailbox_placement import check_pair as check_placement
from check_cache import instructions
from check_prompt_reader import reserved_pair
from check_shared_preparation import admission, check as check_preparation
from check_shared_dispatch import check as check_dispatch
from check_shared_receipt import check as check_receipt
from check_timed_poll import dominates, dominates_any
from check_trusted_mailbox_epoch import compare_real, prepared_fixture, rejection_clock, frame_writer
from check_wipe import block
from compare_response_decoder import Image
from trusted_mailbox_epoch import SHARED_CLIENT


def signal_return(folder, supervisor):
    events = json.loads((folder / supervisor).read_bytes())
    pid = events["retirement_worker_pid"]
    tid = events["retirement_issuer_tid"]
    if any(type(i) is not int or i <= 0 for i in (pid, tid)) or tid == pid:
        raise ValueError("invalid worker or retirement thread identity")
    trace = (folder / "signal.trace").read_text().splitlines()
    pattern = rf"{tid}\s+pidfd_send_signal\([0-9]+<pid:{pid}>, SIGKILL, NULL, 0\)\s+= 0"
    if len(trace) != 1 or not re.fullmatch(pattern, trace[0]):
        raise ValueError("expected one accepted signal from the supervisor to the reserved worker")
    if ("retirement_signal_missing_ns" in events or events["worker_exit_status"] != -signal.SIGKILL
            or not events["retirement_entry_ns"] <= events["retirement_command_ns"] <= events["worker_exit_seen_ns"]):
        raise ValueError("different supervisor signal or subsequent wait observation")


def check_release_waits(image, clock_slots=(0x429de1, 0x429d4a)):
    def entry(suffix):
        addr, = (pc for pc, name in image.names.items() if name.endswith(suffix))
        return addr

    arm = entry("14RequestRelease20after_authentication")
    wait = entry("14RequestRelease4wait")
    rejection_clock(image, arm, wait, *clock_slots)
    for role, checkpoint_role, stack_slot, wait_sites, success_edges, verdict, checkpoint in (
        ("13cover_request", "17client_checkpoint7request", 0x18, (0xa4, 0x1a7, 0x727),
         ((0xb1, 0x1ba), (0x1b4, 0x1ba), (0x739, 0x746)), 0x1ba, 0x783),
        ("15genuine_request", "18genuine_checkpoint7request", 0x20, (0x9e, 0x482, 0x9c4),
         ((0xab, 0x495), (0x48f, 0x495), (0x9d9, 0x9e5)), 0x495, 0xa1b),
    ):
        base = entry("12nitro_client" + role)
        code = instructions(image.path, image.names[base], "t")
        edges = [(base + src, base + dst) for src, dst in success_edges]
        block(code, base + 0x17, f"mov %rdx,{stack_slot:#x}(%rsp)\nmov %rcx,{stack_slot + 8:#x}(%rsp)")
        for relative, (branch, success) in zip(wait_sites, edges):
            site = base + relative
            sleep_call = code[site][0]
            dominates(code, branch, (sleep_call, code[sleep_call][0]))
            end = block(code, site, f"lea {stack_slot:#x}(%rsp),%rdi\ncall {wait:x}\ntest %rax,%rax")
            if end != branch and (code[end][0] != branch or not code[end][1].startswith("lea ")):
                raise ValueError("sleep result flags did not reach branch")
            op, dst = code[branch][1].split()
            if (op != "je" or int(dst, 16) != success) and (op != "jne" or code[branch][0] != success):
                raise ValueError("unexpected successful sleep edge")
        call = code[base + checkpoint][1]
        if not re.fullmatch(r"call [0-9a-f]+", call) or checkpoint_role not in image.names[int(call[5:], 16)]:
            raise ValueError("different checkpoint target")
        dominates_any(code, base + verdict, edges)
        dominates_any(code, base + checkpoint, edges)


def check_role_selection(image, *, contiguous=False, canonical=False, std_crate="Csh0g7Hz38UNf_3std"):
    main = instructions(image.path, "12nitro_client4main", "t")
    base = min(main) + (2 if canonical else 12 if contiguous else 0)
    auth_shift = 5 if canonical else 0
    def call_displacement(site):
        match = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", main[base+site][1])
        if match is None:
            raise ValueError(f"expected linked indirect call at {site:#x}")
        return int(match[1], 16)

    env_disp, alloc_disp = call_displacement(0x479), call_displacement(0x4f5)

    def target(site, suffix):
        op, addr = main[base + site][1].split()
        if op != "call" or not image.names[int(addr, 16)].endswith(suffix):
            raise ValueError(f"unexpected shared call at entry offset {site:#x}")
        return int(addr, 16)

    crate = re.search(r"(Cs[0-9A-Za-z]+_12nitro_client)4main$", image.names[min(main)])
    if not crate:
        raise ValueError("unexpected client crate symbol")
    connect = target(0x3c7 + auth_shift, f"8protocol13connect_nitroNtNtNt{std_crate}3net3tcp9TcpStreamE" + crate[1])
    arm = target(0x42b + auth_shift, "14RequestRelease20after_authentication")
    block(main, base + auth_shift + 0x3c7, f"""call {connect:x}
movzbl 0x17b(%rsp),%r12d
mov 0x58(%rsp),%r13
cmp $0x2,%r12b
je {min(main) + 0x381:x}""")
    block(main, base + auth_shift + 0x42b, f"call {arm:x}\ncmpl $0x1,0x58(%rsp)\njne {base + 0x45e:x}")
    key_end, load = main[base + 0x468]
    key_load = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi", load)
    if not key_load or image.data(".rodata", key_end + int(key_load[1], 16), 22) != b"V3_TRUSTED_CLIENT_ROLE":
        raise ValueError("different role source")
    block(main, base + 0x45e, f"""mov 0x60(%rsp),%r13
mov 0x68(%rsp),%r12
{load}
lea 0x38(%rsp),%rdi
mov $0x16,%edx
call *{env_disp:#x}(%rip)
mov 0x38(%rsp),%rbp
test %rbp,%rbp
jne {base + 0x511:x}""")
    block(main, base + 0x48d, f"""mov 0x48(%rsp),%rax
mov 0x50(%rsp),%rcx
cmp $0x5,%rcx
je {base + 0x4fb:x}
cmp $0x7,%rcx
jne {base + 0x511:x}
mov $0x756e6567,%ecx
xor (%rax),%ecx
mov $0x656e6975,%edx
xor 0x3(%rax),%edx
or %ecx,%edx
jne {base + 0x511:x}""")
    block(main, base + 0x4fb, f"""mov $0x65766f63,%ecx
xor (%rax),%ecx
movzbl 0x4(%rax),%eax
xor $0x72,%eax
or %ecx,%eax
je {base + 0x5c7:x}""")
    role_slot = main[base + 0x479][0] + env_disp
    fail = base + 0x4f5
    block(main, fail, f"call *{alloc_disp:#x}(%rip)")
    if ("3env3var5inner" not in image.names[image.slots[role_slot]] or
            "18handle_alloc_error" not in image.names[image.slots[main[fail][0] + alloc_disp]]):
        raise ValueError("different role lookup or allocation failure")
    auth_edges = ((0x3de + auth_shift, 0x3e0 + auth_shift), (0x435 + auth_shift, 0x45e))
    for src, dst in auth_edges:
        dominates(main, base + 0x479, (base + src, base + dst), noreturn=(fail,))
    for site, role, guards in (
        (0x4e1, "15genuine_request", ((0x4a1, 0x4a3), (0x4b4, 0x4b6))),
        (0x5f2, "13cover_request", ((0x49b, 0x4fb), (0x50b, 0x5c7))),
    ):
        address = target(site, "12nitro_client" + role)
        block(main, base + site - 6, f"mov %r13,%rdx\nmov %r12,%rcx\ncall {address:x}")
        for src, dst in (*auth_edges, (0x487, 0x48d), *guards):
            dominates(main, base + site, (base + src, base + dst), noreturn=(fail,))


def check(client, z3=None):
    image = Image(client, SHARED_CLIENT)
    check_role_selection(image)
    check_preparation(image)
    admission(image)
    check_receipt(image, z3)
    check_dispatch(image)
    if z3 is not None:
        frame_writer(image, z3, 0x5b77e0, 0x4308c6, 0x4308c7, (1081, 32))
    check_release_waits(image)
    print("both request paths share one authentication and clock arm before the trusted role lookup")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--z3", type=Path, help="verify request, response and receipt transfer cursors")
    parser.add_argument("--pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--accepted-pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--require-retirement-return", action="store_true",
                        help="require a recorded successful cleanup pipe write in both rejection captures")
    parser.add_argument("--require-confirmed-retirement", action="store_true",
                        help="require both supervisors to receive confirmation after public acceptance")
    parser.add_argument("--require-core-placement", action="store_true",
                        help="check relay, collector and worker startup affinities in every supplied pair")
    parser.add_argument("--require-preloaded-answer", action="store_true",
                        help="check that both accepted clients had their complete prompt before startup")
    parser.add_argument("--require-fixed-worker-stack", action="store_true",
                        help="require core placement and the capped, locked worker stack in each supplied pair")
    parser.add_argument("--require-pidfd-signal", action="store_true",
                        help="check a syscall trace of the confirmed retirement signal in both roles")
    args = parser.parse_args()
    if args.require_pidfd_signal:
        args.require_confirmed_retirement = True
    if args.require_preloaded_answer and not args.accepted_pair:
        parser.error("--require-preloaded-answer requires --accepted-pair")
    if args.require_retirement_return and not args.pair:
        parser.error("--require-retirement-return requires --pair")
    if (args.require_confirmed_retirement or args.require_core_placement or args.require_fixed_worker_stack) and not (args.pair or args.accepted_pair):
        parser.error("retirement or core placement checks require a fixture pair")
    check(args.client, args.z3)
    if args.pair:
        reserved_pair(*args.pair, shared=True, require_return=args.require_retirement_return,
                      require_confirmation=args.require_confirmed_retirement)
    if args.accepted_pair:
        cover, genuine, verifier = args.accepted_pair
        prepared_fixture(cover, verifier, shared=True, preloaded=args.require_preloaded_answer)
        compare_real(cover, genuine, verifier, require_shadow=True, shared=True,
                     require_confirmation=args.require_confirmed_retirement, preloaded=args.require_preloaded_answer)
    if args.require_core_placement or args.require_fixed_worker_stack:
        for pair in (args.pair, args.accepted_pair):
            if pair:
                check_placement(*pair[:2], fixed_stack=args.require_fixed_worker_stack)
    if args.require_pidfd_signal:
        for pair in (args.pair, args.accepted_pair):
            if pair:
                signal_return(pair[0], "owner.json")
                signal_return(pair[1], "shadow.json")
