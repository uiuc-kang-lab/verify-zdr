"""Follow the original ordinary modular square into its aliased division."""
from encode import EncodeMachine
from layout import SP, abi, callee, initialize, require
from machine import Value, constant
from words import EXIT

OUT, INPUT, FIELD, CTX, TEMP = [0x200000 + i * 4096 for i in range(5)]
DIGITS = {obj: 0x300000 + i*256 for i, obj in enumerate((OUT, INPUT, FIELD))}


def follow(code, pcs, prime, width, top, failure=None):
    require(0 <= top <= width*2, "unavailable square normalization")
    machine = EncodeMachine(code)
    initialize(machine)
    for reg, obj in enumerate((OUT, INPUT, FIELD, CTX)):
        machine.set(f"x{reg}", obj)
    for obj, n in ((OUT, 0), (INPUT, width), (FIELD, 6)):
        machine.store(obj, constant(DIGITS[obj]))
        machine.store(obj+8, constant(n, 32))
        machine.store(obj+16, constant(0, 32))
    inputs = [Value(11+i, 64, f"input{i}") for i in range(width)]
    for i, value in enumerate(inputs):
        machine.store(DIGITS[INPUT]+8*i, value)
    for i in range(6):
        machine.store(DIGITS[FIELD]+8*i, constant(prime >> (64*i)))
    machine.writable = [(SP-1024, SP), (OUT, OUT+24), (DIGITS[OUT], DIGITS[OUT]+96)]
    machine.readonly = [(INPUT, INPUT+24), (DIGITS[INPUT], DIGITS[INPUT]+8*width),
                        (FIELD, FIELD+24), (DIGITS[FIELD], DIGITS[FIELD]+48)]
    trace = []
    products = [Value(21+i, 64, f"square{i}") for i in range(width*2)]
    def args(n):
        return [machine.addr(machine.read(f"x{i}")) for i in range(n)]
    def hook(_, addr):
        name = pcs.by_pc[addr]
        value = None
        if name in ("BN_CTX_start", "BN_CTX_get", "BN_CTX_end"):
            require(args(1) == [CTX], "unexpected square temporary pool")
            if name == "BN_CTX_get":
                value = constant(0 if failure == "temporary" else TEMP)
        elif name == "bn_wexpand":
            require(args(2) == [OUT, 2*width], "wrong growth request")
            value = constant(0 if failure == "growth" else OUT)
        elif name in ("bn_sqr_normal", "bn_sqr_comba4"):
            require(name == ("bn_sqr_comba4" if width == 4 else "bn_sqr_normal"),
                    "wrong square method")
            require(args(2) == [DIGITS[OUT], DIGITS[INPUT]], "wrong square operand addresses")
            if width != 4:
                require(args(4)[2:] == [width, machine.addr(machine.read("sp"))]
                        and args(4)[3]+16*width <= SP-80, "invalid square scratch")
            require(inputs == [machine.load(DIGITS[INPUT]+8*i, 64) for i in range(width)],
                    "square reads an altered input")
            for i, word in enumerate(products):
                machine.store(DIGITS[OUT]+8*i, word)
        elif name == "bn_correct_top":
            require(args(1) == [OUT], "wrong normalization subject")
            before = 0 if failure else width*2
            require(machine.load(OUT+8, 32).value == before and
                    machine.load(OUT+16, 32).value == 0, "unexpected fixed square descriptor")
            if not failure:
                require([machine.load(DIGITS[OUT]+8*i, 64) for i in range(before)] == products,
                        "square normalization consumes different words")
            machine.store(OUT+8, constant(0 if failure else top, 32))
        else:
            return False
        trace.append(name)
        callee(machine, value)
        return True
    entry = pcs["BN_mod_sqr"]
    if failure:
        machine.run(entry, EXIT, hook)
        abi(machine)
        require(machine.addr(machine.read("w0")) == 0, "square failure reported success")
    else:
        machine.run(entry, pcs["BN_div"], hook)
        abi(machine)
        require(args(5) == [0, OUT, OUT, FIELD, CTX], "wrong aliased field division arguments")
        require(machine.load(OUT+8, 32).value == top and
                [machine.load(DIGITS[OUT]+8*i, 64) for i in range(width*2)] == products,
                "wrong normalized numerator")
    require(not machine.guards, "unaccounted square branch")
    require(trace.count("bn_correct_top") == 1 and trace.count("BN_CTX_end") == int(width>0)
            and trace.count("BN_CTX_start") == int(width>0), "unbalanced square caller")
    return trace
