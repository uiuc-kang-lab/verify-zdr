"""Check the ARM64 CLI handoff from a returned Response to its authorized output and destructor."""
import argparse
import json
from pathlib import Path
from importlib.metadata import version
import sys

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / "proof/v2-arm64"), str(ROOT / "proof/model-decoder")]
import request_seal as proof
import request_handoff as request
from client_application_verdict import Response, bytes_le

VEC, RESPONSE, RELEASE = 0x389194, 0x389578, 0x3890a8
CLONE, WRITE, CLOSE, RET = 0x53555c, 0x38ae68, 0x5702d0, 0x38aaf4


def materialize(image, complete):
    """At the private effect return, follow the successful copy and Response constructor."""
    s = Response(image, stack_bytes=0x900, sp_offset=0x200)
    fp = s.sp + s.bv(0x2e0)
    tmp = fp - s.bv(0x20)
    output = s.place("caller_result_slot", 32, True)
    src = s.place("validated_private_response", 61450)
    fresh = s.place("fresh_private_result", 61450, True)
    n = s.length(10, 61450, 17 if complete else 10)
    available = s.symbol("private_workspace_length", 61450)
    cap = s.symbol("fresh_vec_capacity", 61450)
    s.domain.extend([s.a.bvule(n, available), s.a.bvuge(cap, n), s.a.bvult(cap, s.bv(1 << 63))])
    status = s.symbol("validated_status", 0 if complete else 2, 8)
    s.domain.append(s.a.equal(status, s.bv(0, 8)) if complete else
                    s.a.land([s.a.bvuge(status, s.bv(1, 8)), s.a.bvule(status, s.bv(3, 8)), s.a.equal(n, s.bv(10))]))
    s.write(tmp, [0] * 8 + [status] + [0] * 7 + bytes_le(s, n, 8))
    destination = s.sp + s.bv(0x190)
    s.write(destination, s.arbitrary("constructor_output_padding_", 32))
    s.put(sp=s.sp + s.bv(0x340), x0=output)
    s.start(0x389ff4)
    s.until(0x38a020)
    s.add("protocol frame pointer", s.word("x29"), fp)
    s.add("protocol stack base", s.word("sp"), s.sp)
    s.add("preserved caller result address", s.word("x25"), output)
    s.put(x24=src, x26=available)
    s.start(0x38a108)
    s.until(0x512df4)
    s.args("allocate validated record extent", n)
    s.add("fresh vector descriptor slot", s.word("x8"), tmp)
    s.ordinary("fresh response vector allocation", 0x38a17c)
    s.words(tmp, cap, fresh, n)
    s.until(0x56c310)
    s.args("copy exact private record to its new owner", fresh, src, n)
    s.ordinary("bounded disjoint record copy", 0x38a1a0)
    s.until(0x513478)
    s.args("construct from owned descriptor and private status", tmp, s.a.zx(56, status))
    s.add("constructor destination", s.word("x8"), destination)
    s.until(0x38a1c8)
    s.bytes_at("caller owns fresh record with original length and status", output,
               bytes_le(s, cap, 8) + bytes_le(s, fresh, 8) + bytes_le(s, n, 8) + [status])
    return s.result()


def cli(image, mode):
    s = Response(image, stack_bytes=0x1000, sp_offset=512)
    fp = s.sp + s.bv(0x460)
    out = s.sp + s.bv(0x2d0)
    original = s.place("returned_response_allocation", 61450)
    n = s.length(10, 61450, 27 if mode == "complete" else 10)
    capacity = s.symbol("returned_capacity", 61450)
    s.domain.extend([s.a.bvuge(capacity, n), s.a.bvult(capacity, s.bv(1 << 63))])
    status = s.symbol("authenticated_status", int(mode == "rejected"), 8)
    s.domain.append(s.a.equal(status, s.bv(0, 8)) if mode == "complete" else
                    s.a.land([s.a.bvuge(status, s.bv(1, 8)), s.a.bvule(status, s.bv(3, 8))]))
    if mode == "rejected":
        s.domain.append(s.a.equal(n, s.bv(10)))
    record = bytes_le(s, capacity, 8) + bytes_le(s, original, 8) + bytes_le(s, n, 8) + [status] + s.arbitrary("padding_", 7)
    s.write(out, record)
    request = s.arbitrary("private_request_descriptor_", 24)
    s.write(fp - s.bv(0x48), request)
    s.put(x29=fp)
    s.start(0x38aa9c)
    s.until(VEC)
    s.args("drop the request buffer", out)
    s.bytes_at("actual request descriptor", out, request)
    s.ordinary("ordinary disjoint request destruction", 0x38aad0)
    s.until(0x513518)
    s.args("borrow the returned response", fp - s.bv(0x30))
    s.bytes_at("preserved returned descriptor and status", fp - s.bv(0x30), record)
    s.until(RELEASE)
    s.args("release authenticated status and body only", s.a.zx(56, status), original + s.bv(10), n - s.bv(10))
    s.until(0x543020, 0x52720c)
    s.add("status controls stdout acquisition", s.word("pc"), 0x543020 if mode == "complete" else 0x52720c)
    return s.result()


def writer(image, event):
    s = Response(image, stack_bytes=256, sp_offset=64)
    base = s.place("authenticated_body", 61440)
    size = s.length(0, 61440, 0 if event == "empty" else 40)
    fd = s.symbol("cloned_stdout_descriptor", 7, 32)
    err = s.symbol("write_error", 19)
    s.domain.append(s.a.distinct(err, s.bv(0)))
    s.domain.append(s.a.equal(size, s.bv(0)) if event == "empty" else s.a.distinct(size, s.bv(0)))
    s.put(x0=0, x1=base, x2=size, x30=RET)
    s.start(RELEASE)
    s.until(0x543020)
    s.ordinary("access stdout", 0x3890e4)
    s.until(CLONE)
    s.add("clone output pointer", s.word("x8"), s.sp - s.bv(64))
    s.bytes_at("clone stdout fd", s.word("x0"), (1).to_bytes(4, "little"))
    s.ordinary("clone descriptor", 0x3890f8)
    result = s.sp - s.bv(64)
    s.write(result, list((int(event == "clone_error")).to_bytes(4, "little")) + bytes_le(s, fd, 4) + bytes_le(s, err, 8))
    if event == "clone_error":
        s.until(RET, CLOSE, WRITE)
        s.add("clone failure before write", s.word("pc"), RET)
        s.add("return clone error", s.word("x0"), err)
        return s.result()
    if event != "empty":
        s.until(0x38913c)
        s.add("start at first body byte", s.word("x21"), 0)
        # Cut the loop at an arbitrary pending suffix. Completion establishes
        # this invariant initially and each progress or interruption restores it.
        cursor = s.symbol("already_written", 3)
        s.domain.append(s.a.bvult(cursor, size))
        s.put(x21=cursor)
        s.until(WRITE)
        s.add("write current suffix", s.word("x1"), base + cursor)
        s.add("write remaining count", s.word("x2"), size - cursor)
        s.bytes_at("write on cloned stdout", s.word("x0"), bytes_le(s, fd, 4))
        s.ordinary("stdout Sink::write", 0x38914c)
        if event in ("complete", "partial"):
            count = s.symbol("positive_written", 37 if event == "complete" else 7)
            s.domain.extend([s.a.bvugt(count, s.bv(0)), s.a.bvule(count, size-cursor),
                             (s.a.equal if event == "complete" else s.a.distinct)(count, size-cursor)])
            s.put(x0=0, x1=count)
        else:
            s.put(x0={"interrupt":1,"zero":0,"error":2}[event], x1=err if event == "error" else 0)
        s.until(0x38913c, CLOSE)
        if event in ("partial", "interrupt"):
            s.add("continue at write loop", s.word("pc"), 0x38913c)
            s.add("updated prefix length", s.word("x21"), cursor + count if event == "partial" else cursor)
            s.add("same live body", s.word("x20"), base)
            s.add("same length", s.word("x19"), size)
            return s.result()
    s.until(CLOSE)
    s.add("close cloned stdout", s.word("w0"), fd)
    s.ordinary("drop duplicated descriptor", 0x389170)
    s.until(RET)
    s.add("original stack", s.word("sp"), s.sp)
    s.add("output result", s.word("x0"), err if event == "error" else 0x1700000003 if event == "zero" else 0)
    return s.result()


def retirement(image, failed):
    s = Response(image, stack_bytes=0x1000, sp_offset=512)
    owner = s.sp + s.bv(0x460 - 0x30)
    descriptor = s.arbitrary("response_descriptor_", 32)
    s.write(owner, descriptor)
    status = s.symbol("release_result", int(failed))
    s.domain.append((s.a.distinct if failed else s.a.equal)(status, s.bv(0)))
    s.put(x0=status, x29=owner + s.bv(0x30))
    s.start(RET)
    if failed:
        s.until(0x38ac2c)
        s.args("box output error", 8)
        dest = s.place("fresh_error_box", 8, True)
        s.ordinary("successful error boxing allocation", 0x38ab04)
        s.put(x0=dest)
    s.until(RESPONSE)
    s.args("original response owner reaches destructor", owner)
    s.bytes_at("unchanged descriptor at destructor entry", owner, descriptor)
    return s.result()


def run(path):
    data = path.read_bytes()
    proof.require(proof.digest(data) == proof.REVISED, "different client")
    cases = {mode:cli(data,mode) for mode in ("complete", "rejected")}
    for complete in (False, True):
        cases["materialize/" + ("complete" if complete else "status")] = materialize(data, complete)
    for event in ("empty", "complete", "partial", "interrupt", "error", "zero", "clone_error"):
        cases["write/" + event] = writer(data,event)
    for failed in (False, True):
        cases["retire/" + ("error" if failed else "ok")] = retirement(data, failed)
    receipt_path = ROOT / request.WRITERS
    parent = request.load(receipt_path, "receipt_native_cuts")
    base = proof.archived(parent.PRIOR, parent.PINS[parent.PRIOR])
    for name, expected in base["source_inputs_sha256"].items():
        proof.require(proof.digest((ROOT / name).read_bytes()) == expected, "different verifier source " + name)
    proof.require(version("triton-library") == base["triton"], "different Triton")
    for name, case in cases.items():
        proof.require(case["obligations"] > 0 and set(case["unsat_batches"]) == {"Z3", "Bitwuzla"}
                      and min(case["unsat_batches"].values()) > 0, "missing solver proof " + name)
    return {"checker_sha256": proof.digest(Path(__file__).read_bytes()), "client_sha256": proof.REVISED,
            "stock_verifier_sha256": parent.PINS[parent.PRIOR], "triton": base["triton"], "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revised", type=Path)
    print(json.dumps(run(parser.parse_args().revised), sort_keys=True, indent=2))
