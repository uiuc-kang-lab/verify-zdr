"""Exercise the new collector on a fresh local enrolled process stopped before private input."""
import argparse
import ctypes
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_worker_runtime_class import RUST_MAIN
from startup_count_grants import CONT, TRACEME, hwbreak, image_fd, ip, ptrace, quiesce, require, trap
from stage_worker_runtime import stage


def check(client):
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        stage(out)
        (out / "driver.c").write_text("""
#define main census_main
#include "probe.c"
#undef main
int inspect(int child, unsigned long base, unsigned char *result) {
    struct state s={.child=child,.base=base};
    if(!worker_class(&s)) return 0;
    memcpy(result,s.report+12,4);
    return s.report[5]==1;
}
""")
        prefix = os.getenv("OPENSSL_PREFIX")
        crypto = ["-I" + prefix + "/include", prefix + "/lib/libcrypto.a"] if prefix else ["-lcrypto"]
        subprocess.run(["cc", "-shared", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-Wno-deprecated-declarations", out / "driver.c", *crypto, "-o", out / "driver.so"], check=True)
        inspect = ctypes.CDLL(str(out / "driver.so")).inspect
        inspect.argtypes = (ctypes.c_int, ctypes.c_ulong, ctypes.POINTER(ctypes.c_ubyte))
        fd = image_fd(client)
        try:
            child = os.fork()
            if child == 0:
                try:
                    signal.signal(signal.SIGSEGV, signal.SIG_DFL)
                    signal.signal(signal.SIGBUS, signal.SIG_DFL)
                    ptrace(TRACEME, 0)
                    os.kill(os.getpid(), signal.SIGSTOP)
                    os.execve(fd, ["/opt/v3/nitro-framed-client"], {})
                finally:
                    os._exit(120)
            try:
                base = quiesce(child, fd)
                hwbreak(child, 0, base + RUST_MAIN)
                hwbreak(child, 7, 1)
                ptrace(CONT, child)
                trap(child, 4)
                require(ip(child) == base + RUST_MAIN, "different local Rust entry")
                result = (ctypes.c_ubyte * 4)()
                require(inspect(child, base, result) == 1, "runtime class fields unavailable")
                require(inspect(child, 0, result) == 0, "incorrect image mapping accepted")
                return list(result)
            finally:
                os.kill(child, signal.SIGKILL)
                os.waitpid(child, 0)
        finally:
            os.close(fd)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    print(check(parser.parse_args().client))
