"""Run the admitted worker frame on either completed read_handshake result through failure or response."""
from copy import deepcopy
from types import FunctionType

import first_flight_responder as lower
from check_finished_channel import GENERATE, READ, SPLIT, WRITE, labels
from finish_byte_machine import octets
from kv_lifetime_machine import require


def caller(code, outcome, owned=True):
    # Capture the actual caller stack before read_handshake allocates its frame.
    # The returning reader preserves the inputs used by its outer caller.
    captures = []
    class Capture(lower.Owner):
        def instruction(self, instruction):
            if instruction.address == READ:
                captures.append(deepcopy(self))
            return super().instruction(instruction)
    lower_run = lower.dispatch
    checked = FunctionType(lower_run.__code__, dict(lower_run.__globals__, Owner=Capture), lower_run.__name__)
    checked(code, "body", 48, owned)
    m, = captures
    x = m.x
    def view(p, n):
        return octets(m.read(p, n), n)
    opt, adapter, state = (x[f"x{i}"] for i in range(3))
    sender = view(lower.PACKET, 32)
    committed = labels("first HMAC expand",32) + labels("updated transcript hash",32)
    generated, reply = labels("returned responder ephemeral",32), labels("writer response",48)
    writer_state, keys = labels("writer exit state",64), labels("split receive and send keys",64)
    matched = outcome != "tag_mismatch"
    require(outcome in ("tag_mismatch", "rng_error", "writer_error", "send"), "unknown caller outcome")
    pc = m.external_return(READ)
    m.write(opt,1,int(matched))
    if matched:
        m.write(opt.plus(1),32,sender)
        m.write(state,64,committed)
    symbols = []
    for steps in range(1500):
        if pc == GENERATE:
            require(matched and not symbols and x["x0"] == adapter, "fresh response randomness requires accepted peer")
            dest = x["x8"]
            pc = m.external_return(pc)
            m.write(dest,1,int(outcome != "rng_error"))
            if outcome != "rng_error":
                m.write(dest.plus(1),32,generated)
            symbols.append("generate")
            continue
        if pc == WRITE:
            require(symbols == ["generate"] and outcome in ("writer_error","send"), "response writer eligibility")
            require(x["x0"] == adapter and x["x1"] == state and view(state,64) == committed,
                    "writer uses accepted state")
            require(view(x["x2"],32) == generated and view(x["x3"],32) == sender,
                    "writer uses generated secret and actual peer")
            if outcome == "send":
                m.write(x["x4"],48,reply)
                m.write(state,64,writer_state)
            pc = m.external_return(pc)
            m.put("w0", int(outcome == "send"))
            symbols.append("write_handshake")
            continue
        if pc == SPLIT:
            require(outcome == "send" and symbols == ["generate","write_handshake"]
                    and x["x1"] == adapter and view(x["x2"],64) == writer_state and x["x3"] == 0,
                    "responder Split derives from successful writer")
            m.write(x["x0"],64,keys)
            m.write(x["x2"],64,0)
            pc = m.external_return(pc)
            symbols.append("split")
            continue
        if pc in (lower.DROP_HANDSHAKE,lower.DROP_STAGE,lower.DEALLOCATE,0xB0637C):
            if pc == lower.DEALLOCATE:
                require(owned and x["x0"] == lower.A("evidence") and x["x1"] == lower.NONZERO_CAPACITY
                        and x["x2"] == 1, "release owned document")
            pc = m.external_return(pc)
            continue
        if pc == lower.FAILED:
            expected = {"tag_mismatch": [], "rng_error": ["generate"], "writer_error": ["generate","write_handshake"]}
            require(outcome in expected and symbols == expected[outcome] and x["x0"] == 4 and x["sp"] == lower.WORK,
                    "failed handshake cannot send a response")
            return {"endpoint": hex(pc), "error": 4, "calls": symbols, "steps": steps}
        if pc == 0xB06554:
            require(outcome == "send" and symbols == ["generate","write_handshake","split"], "response requires success")
            require((x["x0"],x["x1"],x["x2"],x["x3"],x["x30"]) ==
                    (lower.SOCKET,lower.REPLY,48,48,0xB05C6C) and view(lower.REPLY,48) == reply
                    and view(lower.DESCRIPTOR,64) == keys, "original socket, reply bytes and ordered keys")
            return {"endpoint": hex(pc), "wire_bytes": 48, "calls": symbols, "steps": steps}
        require(pc in code, f"unsupported caller route {pc!r}")
        mpc = pc
        try:
            pc = m.instruction(code[pc])
        except ValueError as exc:
            raise ValueError(f"native caller {mpc:#x}: {exc}") from exc
    raise ValueError("caller exceeded its finite instruction bound")
