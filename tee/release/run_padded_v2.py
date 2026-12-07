"""Launch the first V2 software profile on the trusted Linux client host."""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import platform
import sys

from gate import verify_signature

# The measured service, deployment and PCRs are fields of the signed client
# policy. Both binaries statically select the Noise suite and its resolver.
POLICY = "65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012"
CLIENT = "108970bd587d6717ce0c644cac67d2ee27af09578134f9c184596e8b69e0cca5"
CLIENT_BYTES = 7123920


def snapshot(name, data):
    fd = os.memfd_create(name, os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC)
    try:
        with os.fdopen(os.dup(fd), "wb") as out:
            out.write(data)
        os.lseek(fd, 0, os.SEEK_SET)
        fcntl.fcntl(fd, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_SHRINK
                    | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SEAL)
        return fd
    except BaseException:
        os.close(fd)
        raise


def launch(client, policy, operator_key, relay, tokens):
    if platform.machine() != "x86_64":
        raise ValueError("this profile requires a native x86_64 client")
    signed = verify_signature(policy, operator_key)
    if hashlib.sha256(signed).hexdigest() != POLICY:
        raise ValueError("policy outside the qualified profile")
    with client.open("rb") as source:
        binary = source.read(CLIENT_BYTES + 1)
    if hashlib.sha256(binary).hexdigest() != CLIENT:
        raise ValueError("client outside the qualified profile")
    executable = snapshot("v2-client", binary)
    try:
        config = snapshot("v2-policy", signed)
        try:
            os.set_inheritable(config, True)
            os.execve(executable, ["nitro-client", f"/proc/self/fd/{config}", relay, tokens], {})
        finally:
            os.close(config)
    finally:
        os.close(executable)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("policy", type=Path, help="approved client policy with an adjacent .sig")
    parser.add_argument("operator_key", type=Path, help="independently trusted operator public key")
    parser.add_argument("relay")
    parser.add_argument("tokens")
    try:
        launch(**vars(parser.parse_args()))
    except (ValueError, OSError) as error:
        sys.exit(str(error))
