"""Byte origins from an ordinary completed first-flight frame to the responder's Noise reader."""
from check_finished_channel import CIPHER_TABLE, DEALLOCATE, FINISH, READ, labels
from finish_byte_machine import A, NONZERO_CAPACITY, octets
from kv_lifetime_machine import require
from responder_owner_machine import FRAME, Owner

WORK = A("stack")
STARTED = WORK.plus(0x160)
PACKET = WORK.plus(0x3E0)
REPLY = WORK.plus(0x410)
DESCRIPTOR = WORK.plus(0x570)
REPORT = WORK.plus(0x448)
SOCKET = A("stream")
# Physical offsets below/above the same worker SP at the responder reader call.
READER_OFFSETS = {"sp": -2832, "x0": -2224, "x1": -2496, "x2": -2440, "x3": -2376, "x4": 992}
HASH, DH = 0xB0EC5C, 0xB0EA80
FAILED, DROP_STAGE, DROP_HANDSHAKE = 0xB13848, 0xB05E38, 0xB0D83C


def dispatch(code, kind, n=0, owned=True):
    m = Owner()
    m.put("x29", WORK.plus(0x820))
    m.put("x0", 1)  # Checked::write_all returned success for the offer body
    m.write(WORK.plus(0x138), 8, SOCKET)
    m.write(STARTED, 8, NONZERO_CAPACITY if owned else 0)
    m.write(STARTED.plus(8), 8, A("evidence"))
    m.write(STARTED.plus(355), 1, 4)  # retained responder stage, from the upstream owner proof
    m.write(STARTED.plus(64), 8, A("cipher"))
    m.write(STARTED.plus(72), 8, CIPHER_TABLE)

    def view(p, size):
        return octets(m.read(p, size), size)

    def abi(*values):
        return tuple(m.value(f"x{i}") for i in range(len(values))) == values

    original = view(STARTED, 632)
    stream = labels("first frame body byte", 48)
    route = []
    pc = 0xB05A68
    causes = {"read_error": 3, "length_error": 4}
    frame_seen = False
    for step in range(1400):
        if pc == FRAME:
            require(not frame_seen and abi(DESCRIPTOR, SOCKET, PACKET, 48, 48)
                    and m.value("x30") == 0xB05A90, "first-frame arguments")
            require(view(PACKET, 48) == (0,) * 48, "first-flight buffer initialization")
            frame_seen = True
            # The generic receive-loop obligations give these exit registers
            # and bytes. Execute this same call's prologue, return descriptor
            # stores, saved-register reloads and RET here, including on errors.
            m.go(code, FRAME, 0xB06494)
            require(m.value("x19") == DESCRIPTOR and m.value("x20") == PACKET
                    and m.value("x21") == SOCKET and m.value("x22") == m.value("x23") == 48,
                    "concrete receive loop instantiation")
            m.external_return(0xB13870)  # poison final io_step's volatile outputs
            if kind in causes:
                # A read failure can follow an incomplete body. No error path
                # may treat that unspecified prefix as a handshake packet.
                m.write(PACKET, 48, labels("unspecified failed frame buffer", 48))
                pc = 0xB06528 if kind == "read_error" else 0xB064D4
            else:
                require(kind == "body" and 1 <= n <= 48, "outside admitted frame")
                m.write(PACKET, n, stream[:n])
                m.put("x24", n)
                pc = 0xB0651C
            route.append("frame")
            continue
        if pc == 0xB05A90:
            require(frame_seen and m.value("sp") == WORK and m.value("x29") == WORK.plus(0x820),
                    "frame restored live caller stack")
            require(m.read(DESCRIPTOR, 1) == int(kind in causes), "frame Result discriminant")
            if kind in causes:
                require(m.read(DESCRIPTOR.plus(1), 1) == causes[kind], "frame Result error")
            else:
                require(m.read(DESCRIPTOR.plus(8), 8) == n, "frame Result body extent")
        if pc in (DROP_STAGE, DROP_HANDSHAKE, DEALLOCATE):
            if pc == DEALLOCATE:
                require(owned and abi(A("evidence"), NONZERO_CAPACITY, 1), "owned document release")
            elif pc == DROP_STAGE:
                require(kind in causes and abi(STARTED.plus(24)), "frame-error stage drop")
            else:
                require(kind == "body" and n < 48, "only short frames take this handshake drop")
                require(view(m.value("x0"), 408) == original[24:432], "short-frame context ownership")
            route.append(hex(pc))
            pc = m.external_return(pc)
            continue
        if pc == FAILED:
            require(frame_seen and m.value("sp") == WORK, "worker failure return frame")
            require(m.value("w0") == causes.get(kind, 4), "worker failure code")
            drops = [hex(DROP_STAGE if kind in causes else DROP_HANDSHAKE)]
            require(route == ["frame"] + drops + ([hex(DEALLOCATE)] if owned else []),
                    "reader or release order on rejected frame")
            return {"endpoint": hex(pc), "worker_error": m.value("w0"), "steps": step}
        if pc == FINISH:
            require(frame_seen and kind == "body", "finish requires a completed body")
            require(abi(DESCRIPTOR, PACKET, n, REPLY) and m.value("x8") == REPORT, "finish slice ABI")
            require(view(DESCRIPTOR, 632) == original, "complete original Started value")
            require(view(PACKET, n) == stream[:n] and view(REPLY, 48) == (0,) * 48, "finish packet bytes")
        if pc == READ:
            require(kind == "body" and n == 48 and route == ["frame"], "reader requires exact frame")
            require(m.value("x4") == PACKET and m.value("x5") == 48
                    and m.value("x30") == 0xB08AB8, "original responder reader slice")
            require(view(m.value("x1"), 56) == original[24:80]
                    and view(m.value("x2"), 64) == original[80:144]
                    and view(m.value("x3"), 32) == original[144:176], "reader context, state and private seed")
            require(view(PACKET, 32) == stream[:32] and view(PACKET.plus(32), 16) == stream[32:],
                    "peer and tag origins at reader entry")
            require(all(m.value(reg) == WORK.plus(off) for reg, off in READER_OFFSETS.items()),
                    "reader physical stack interface")
            provider, state, secret = (m.value(f"x{i}") for i in (1, 2, 3))
            route.append("reader")
        if pc == HASH:
            require(route == ["frame", "reader"] and m.value("x21") == PACKET, "reader starts with frame pointer")
            peer, hashed = m.value("x3"), m.value("x8")
            require(abi(provider, state.plus(32), 32, peer, 32) and view(peer, 32) == stream[:32],
                    "hash receives exact peer")
            pc = m.external_return(pc)
            m.write(hashed, 32, labels("mixed transcript", 32))
            route.append("hash")
            continue
        if pc == DH:
            require(route == ["frame", "reader", "hash"] and abi(provider, secret, peer)
                    and view(peer, 32) == stream[:32] and m.value("x21") == PACKET
                    and view(PACKET.plus(32), 16) == stream[32:], "DH receives exact peer and tag remains live")
            return {"endpoint": hex(pc), "reader": hex(READ), "steps": step}
        require(pc in code, f"unapproved first-flight route {pc!r}")
        pc = m.instruction(code[pc])
    raise ValueError("first-flight route exceeded instruction bound")
