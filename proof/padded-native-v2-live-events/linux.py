"""Linux ptrace custody and native x86-64 execution breakpoints."""
import ctypes
import errno
import os
import signal
import struct

LIBC = ctypes.CDLL(None, use_errno=True)
PTRACE = LIBC.ptrace
PTRACE.restype = ctypes.c_long
PTRACE.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p)

TRACEME, PEEKDATA, PEEKUSER, POKEUSER, CONT, GETREGS = 0, 2, 3, 6, 7, 12
SETOPTIONS, GETEVENTMSG, GETSIGINFO = 0x4200, 0x4201, 0x4202
FORK, VFORK, CLONE, EXEC = 1, 2, 3, 4
OPTIONS = (1 << FORK) | (1 << VFORK) | (1 << CLONE) | (1 << EXEC) | (1 << 20)
TRAP_HWBKPT = 4
X86_USER_DEBUGREG = 848
X86_DR6_CLEAR = 0xFFFF0FF0


def ptrace(command, pid, address=0, arg=0):
    ctypes.set_errno(0)
    result = PTRACE(command, pid, address, arg)
    errno = ctypes.get_errno()
    if result == -1 and errno:
        raise OSError(errno, os.strerror(errno))
    return result


def wait(pid, flags=0):
    child, status = os.waitpid(pid, flags)
    if child != pid:
        raise ValueError("wait returned a different child")
    return status


def exit_status(status):
    if os.WIFEXITED(status):
        return os.WEXITSTATUS(status)
    if os.WIFSIGNALED(status):
        return 128 + os.WTERMSIG(status)
    return None


def begin_exec(pid):
    state = wait(pid)
    if not os.WIFSTOPPED(state) or os.WSTOPSIG(state) != signal.SIGSTOP or state >> 16:
        raise ValueError("missing owned child's initial ptrace stop")
    ptrace(SETOPTIONS, pid, 0, OPTIONS)
    ptrace(CONT, pid)
    state = wait(pid)
    if not os.WIFSTOPPED(state) or os.WSTOPSIG(state) != signal.SIGTRAP or state >> 16 != EXEC:
        raise ValueError("missing original child's exec stop")
    if event_task(pid) != pid:
        raise ValueError("exec changed the enrolled thread identity")


def terminate(pid, pidfd):
    try:
        signal.pidfd_send_signal(pidfd, signal.SIGKILL)
    except ProcessLookupError:
        pass
    try:
        while exit_status(wait(pid)) is None:
            # A signal-delivery stop still needs to be resumed before reaping.
            try:
                ptrace(CONT, pid, 0, signal.SIGKILL)
            except ProcessLookupError:
                pass
    except ChildProcessError:
        pass


def event_task(pid):
    child = ctypes.c_ulong()
    ptrace(GETEVENTMSG, pid, 0, ctypes.addressof(child))
    return child.value


def extra_child(pid):
    """Retire an unexpected creation before allowing either task to run."""
    tid = event_task(pid)
    if tid <= 0 or tid == pid:
        raise ValueError("invalid new traced task identity")
    # The inherited ptrace stop makes the TID live without PID reuse here.
    os.kill(tid, signal.SIGKILL)
    try:
        while exit_status(wait(tid, 0x40000000)) is None:  # __WALL includes a traced thread.
            ptrace(CONT, tid, 0, signal.SIGKILL)
    except ChildProcessError:
        pass
    except OSError as error:
        if error.errno != errno.ESRCH:
            raise


def signal_info(pid):
    buf = ctypes.create_string_buffer(128)
    ptrace(GETSIGINFO, pid, 0, ctypes.addressof(buf))
    signo, _, cause, address = struct.unpack_from("=iii4xQ", buf)
    return signo, cause, address


def read_reg(pid, slot):
    return ptrace(PEEKUSER, pid, X86_USER_DEBUGREG + 8 * slot) & ((1 << 64) - 1)


def write_reg(pid, slot, value):
    ptrace(POKEUSER, pid, X86_USER_DEBUGREG + 8 * slot, value)


def enables(sites):
    return sum(1 << (2 * slot) for slot in range(len(sites)))


def arm(pid, sites):
    if len(sites) > 4 or len(set(sites)) != len(sites):
        raise ValueError("invalid x86 execution breakpoint set")
    write_reg(pid, 7, 0)
    for slot, site in enumerate(sites):
        write_reg(pid, slot, site)
    write_reg(pid, 6, X86_DR6_CLEAR)
    write_reg(pid, 7, enables(sites))


def instruction_pointer(pid, sites, info):
    registers = (ctypes.c_uint64 * 27)()
    ptrace(GETREGS, pid, 0, ctypes.addressof(registers))
    pc, sp = registers[16], registers[19]
    verify_breakpoint(info, pc, read_reg(pid, 6), read_reg(pid, 7),
                      tuple(read_reg(pid, slot) for slot in range(len(sites))), sites)
    return pc, sp


def verify_breakpoint(info, pc, dr6, dr7, addresses, sites):
    signo, cause, reported_address = info
    if signo != signal.SIGTRAP or cause != TRAP_HWBKPT or reported_address != pc:
        raise ValueError("unexpected breakpoint signal")
    if addresses != sites or not sites or dr7 != enables(sites):
        raise ValueError("unexpected execution breakpoint configuration")
    if pc not in sites or dr6 & 0xE00F != 1 << sites.index(pc):
        raise ValueError("unexpected hardware breakpoint slot")


def approved_descriptor(pid, sp):
    # At the checked approval edge main still holds its TcpStream at rsp+4.
    word = ptrace(PEEKDATA, pid, sp)
    fd = (word >> 32) & 0xFFFFFFFF
    if fd < 3 or fd > 0x7FFFFFFF:
        raise ValueError("invalid approved stream descriptor")
    return fd
