"""Read the activation at the real embedding return, before the first model layer."""
import socket
import struct
import subprocess
import time


def command(conn, body):
    """One ASCII GDB remote packet in acknowledged mode."""
    data = body.encode("ascii")
    conn.sendall(b"$" + data + f"#{sum(data)%256:02x}".encode())
    if conn.recv(1) != b"+" or conn.recv(1) != b"$":
        raise ValueError("unexpected debugger packet header")
    answer = bytearray()
    while True:
        byte = conn.recv(1)
        if not byte:
            raise EOFError("debugger closed mid-packet")
        if byte == b"#":
            break
        answer.extend(byte)
    with conn.makefile("rb",buffering=0) as inp:
        checksum = inp.read(1) + inp.read(1)
    if checksum != f"{sum(answer)%256:02x}".encode():
        raise ValueError("debugger packet checksum mismatch")
    conn.sendall(b"+")
    return answer.decode("ascii")


def observe(args, model, token, directory):
    path = directory / "embedding-gdb.sock"
    path.unlink(missing_ok=True)
    with subprocess.Popen([*args[:-1], "-g", str(path), args[-1]],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          pass_fds=(model.fileno(),)) as proc:
        try:
            proc.stdin.write(struct.pack("<4Q",3,token,151936,model.fileno()))
            proc.stdin.close()
            with socket.socket(socket.AF_UNIX) as conn:
                conn.settimeout(20)
                for _ in range(200):
                    try:
                        conn.connect(str(path))
                        break
                    except (FileNotFoundError,ConnectionRefusedError):
                        if proc.poll() is not None:
                            raise ValueError(proc.stderr.read().decode())
                        time.sleep(0.01)
                else:
                    raise TimeoutError("QEMU debugger socket did not open")
                if command(conn,"Z0,b3ddf4,4") != "OK" or not command(conn,"c").startswith("T05"):
                    raise ValueError("did not reach the linked embedding return")
                regs = bytes.fromhex(command(conn,"g"))
                if struct.unpack_from("<Q",regs,32*8)[0] != 0xb3ddf4:
                    raise ValueError("unexpected observed program counter")
                descriptor = bytes.fromhex(command(conn,"m41000000,68"))
                table, size = struct.unpack_from("<QQ",descriptor,8)
                if not table or size != 1192099840:
                    raise ValueError("constructor did not retain the packed weights")
                activation = b"".join(bytes.fromhex(command(conn,f"m{0x41000068+i:x},100"))
                                      for i in range(0,4096,256))
                model.seek(2048*token)
                expected = b"".join(b"\0\0"+u.to_bytes(2,"little") for u, in
                                    struct.iter_unpack("<H",model.read(2048)))
                if activation != expected:
                    raise ValueError("wrong native activation at the embedding return")
        finally:
            # This observation ends at the embedding cut, before model layers run.
            proc.kill()
            proc.wait()
