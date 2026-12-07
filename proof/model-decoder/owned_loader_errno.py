"""Linux errno classification on the linked, registered Rust OS-functions path."""

from capstone.arm64 import ARM64_EXT_UXTW, ARM64_OP_IMM, ARM64_SFT_LSL
from chat_format_cuts import bank, same, stores
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, narrow, plus, rd
from transport_seal_state import returned


def error_claims(program, trace, names, check):
    class ErrorTrace(trace):
        def walk(self, stops, decisions=()):
            ins = self.program[self.pc]
            args = ins.operands
            reg = lambda i: register(ins, args[i])
            if ins.mnemonic == "mrs":
                require(ins.op_str == "x0, tpidr_el0", "wrong TLS read")
                self.x[0] = "tls"
            elif ins.mnemonic == "nop":
                pass
            elif ins.mnemonic == "adr":
                self.put(reg(0), bv(args[1].imm))
            elif ins.mnemonic == "orr":
                require(
                    args[2].shift.type == ARM64_SFT_LSL and args[2].shift.value == 32,
                    "errno tagging shift",
                )
                self.put(
                    reg(0),
                    app(
                        "bvor", self.get(reg(1)), app("bvshl", self.get(reg(2)), bv(32))
                    ),
                )
            elif ins.mnemonic == "ldrsw":
                mem = args[1].mem
                require(
                    not mem.index and not mem.disp and not ins.writeback,
                    "unexpected error word address",
                )
                self.put(
                    reg(0),
                    app(
                        "(_ sign_extend 32)",
                        self.read(self.get(ins.reg_name(mem.base)), 32),
                    ),
                )
            elif ins.mnemonic == "ldrb" and args[1].ext:
                mem = args[1].mem
                require(
                    args[1].ext == ARM64_EXT_UXTW
                    and not args[1].shift.value
                    and not mem.disp
                    and not ins.writeback,
                    "errno table index",
                )
                index = app("(_ zero_extend 32)", self.get(ins.reg_name(mem.index)))
                ptr = app("bvadd", self.get(ins.reg_name(mem.base)), index)
                self.put(reg(0), app("(_ zero_extend 24)", rd(ptr, 8)))
            elif (
                ins.mnemonic == "cmn"
                and args[1].type == ARM64_OP_IMM
                and args[1].shift.value
            ):
                require(
                    reg(0) == "x0"
                    and args[1].shift.type == ARM64_SFT_LSL
                    and args[1].shift.value == 12,
                    "Linux error range check",
                )
                self.flags = {"hi": app("bvugt", self.x[0], bv(-(args[1].imm << 12)))}
            else:
                return super().walk(stops, decisions)
            require(not decisions, "unexpected branch")
            self.pc += 4
            return self

    names.add("errno")
    operating_error = join(
        app("bvuge", "errno", bv(1)), app("bvule", "errno", bv(4095))
    )
    tls_word = plus("tls", -164)
    encoded = app("bvor", bv(2), app("bvshl", "errno", bv(32)))
    converted = ErrorTrace(program, 0xB86B54)
    converted.sp = Stack(32)
    converted.x[0] = app("bvneg", "errno")
    where = converted.path({0xB86804}, [0xB86B68])
    address = where.at(where.pc).path({None})
    check(
        "errno.location",
        address,
        operating_error,
        returns=same((address.x[0], tls_word), (address.ret, bv(0xB86B7C))),
    )
    store = address.at(0xB86B7C).path({None})
    check(
        "errno.musl",
        store,
        operating_error,
        returned=bank(store, {0: bv(-1)}),
        tls=stores(store, [(tls_word, 32, narrow("errno", 32))]),
    )
    # The active standard-library table is checked in File::read and then
    # looked up again by read_step. A first-time registration is a separate call.
    file = ErrorTrace(program, 0xB6E970)
    file.sp = Stack(32)
    f = file.path({0xB8FDA0})
    err = returned(f, 0xB6E980)
    err.x[0] = store.x[0]
    err.path({0xB86804}, [0xB6E990])
    f = returned(err, 0xB6E9A8)
    f.x[0] = tls_word
    table = bv(0xBAEA40)
    installed = join(
        eq(rd(bv(0xBC1718), 64), table), eq(rd(tls_word, 32), narrow("errno", 32))
    )
    f.path({None})
    check(
        "errno.native_file",
        f,
        join(operating_error, installed),
        args=bank(f, {0: bv(1), 1: encoded}),
    )
    classify = ErrorTrace(program, 0xB41554)
    classify.sp = Stack(64)
    classify.x[0], classify.x[1], classify.x[8] = bv(1), encoded, "out"
    get = classify.path({0xB9561C}, [0xB41578])
    table_ret = get.at(get.pc).path({None})
    check("errno.table", table_ret, installed, ptr=bank(table_ret, {0: table}))
    first = returned(get, 0xB415B4)
    first.x[0] = table_ret.x[0]
    first.path({0xB415C0})
    require(
        program[first.pc].mnemonic == "blr" and program[first.pc].op_str == "x8",
        "unexpected classification dispatch",
    )
    check(
        "errno.dispatch",
        first,
        join(operating_error, installed),
        args=bank(first, {0: "errno", 8: bv(0xB6BA6C)}),
    )
    decoder = ErrorTrace(program, 0xB6BA6C)
    decoder.x[0] = "errno"
    inside = app("bvule", "errno", bv(122))
    known = decoder.at(decoder.pc).path({None})
    unknown = decoder.at(decoder.pc).path({None}, [0xB6BA74])
    lookup = rd(app("bvadd", bv(0xAD637C), app("bvsub", "errno", bv(1))), 8)
    check(
        "errno.known",
        known,
        operating_error,
        inside,
        value=eq(narrow(known.x[0], 8), lookup),
    )
    check(
        "errno.other",
        unknown,
        operating_error,
        app("not", inside),
        value=eq(unknown.x[0], bv(43)),
    )
    # The 122 literal lookup bytes are independently loaded from each full ELF.
    interrupt = eq("errno", bv(4))
    kind = app("ite", inside, lookup, bv(43, 8))
    result = returned(first, 0xB415C0)
    result.x[0] = app("(_ zero_extend 56)", kind)
    retry = result.at(result.pc).path({None}, [0xB41620])
    check(
        "errno.retry",
        retry,
        operating_error,
        interrupt,
        output=stores(retry, [("out", 8, bv(1, 8))]),
    )
    second = result.at(result.pc).path({0xB9561C}, [0xB415D4, 0xB415F0, 0xB4163C])
    check("errno.noninterrupted", second, operating_error, app("not", interrupt))
    repeat = returned(second, 0xB416AC)
    repeat.x[0] = table
    repeat.path({0xB416B8})
    require(
        program[repeat.pc].mnemonic == "blr" and program[repeat.pc].op_str == "x8",
        "unexpected second errno dispatch",
    )
    check(
        "errno.recheck",
        repeat,
        operating_error,
        args=bank(repeat, {0: "errno", 8: bv(0xB6BA6C)}),
    )
    failed = returned(repeat, 0xB416B8)
    failed.x[0] = app("(_ zero_extend 56)", kind)
    failed.path({None})
    check(
        "errno.failure",
        failed,
        operating_error,
        output=stores(failed, [(plus("out", 1), 8, kind), ("out", 8, bv(2, 8))]),
    )
