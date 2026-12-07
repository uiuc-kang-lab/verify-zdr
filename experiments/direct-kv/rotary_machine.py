"""Replay the candidate's actual 24 norm-and-rotate heads using the linked decoder."""

from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from types import SimpleNamespace

from check_numerical import DECODER
from check_heads import result
from head_path import Address, MASK, WEIGHTS
from norm_body import Machine, NormLayout


def stack(offset):
    # The existing instruction interpreter names its scratch [272,784).
    # Physical SP is coordinate -16, so that name denotes [SP+288,SP+800).
    return Address("stack", offset - 16)


def profile(entries):
    pc = int(entries["model_step"]["pc"], 16)
    norm = int(entries["norm"]["pc"], 16)
    # Give the unchanged instruction semantics a private set of bound PCs.
    # The shared module and every historical decoder retain their own layout.
    spec = spec_from_file_location("direct_head_path", DECODER / "head_path.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    module.STEP, module.BEGIN, module.END, module.NORM = (
        pc,
        pc + 0x780,
        pc + 0x1258,
        norm,
    )
    module.LINKS = [pc + 0x81C] * 16 + [
        pc + i for i in (0x98C, 0xABC, 0xBE0, 0xD04, 0xE28, 0xF4C, 0x1070, 0x1194)
    ]
    module.Machine = partial(
        Machine,
        layout=NormLayout(
            norm,
            int(entries["sqrtf"]["pc"], 16),
            norm + 0xDC,
            norm + 0x68,
            norm + 0x1A8,
        ),
    )
    return module


def seed(module):
    obj = lambda off: Address("obj", off)
    idx = Address("index")
    regs = [None] * 31
    for i, v in [
        (19, obj(0)),
        (20, stack(288)),
        (22, 2),
        (23, Address("model", WEIGHTS)),
        (24, 262144),
        (25, 4200),
        (26, idx),
        (27, obj(8296)),
        (28, stack(544)),
    ]:
        regs[i] = v
    # Relative model coordinate WEIGHTS denotes the current layer's proven
    # start. All model accesses are constant byte offsets from that pointer.
    cells = {
        16: Address("logits"),
        24: obj(20328),
        32: obj(19816),
        40: obj(19304),
        48: obj(18792),
        56: obj(18280),
        64: obj(17768),
        72: obj(17256),
        80: obj(16744),
        88: obj(40),
        104: obj(8296),
        112: 262144,
        120: obj(16488),
        128: 60,
        136: obj(8552),
        152: Address("position"),
        168: obj(32872),
        176: obj(20584),
        184: Address("layer"),
        200: 2,
        208: MASK - 59,
        216: 60,
        224: Address("rope"),
        232: Address("rope", 4),
    }
    return SimpleNamespace(
        pc=module.BEGIN,
        regs=regs,
        sp=stack(0),
        slots={stack(k): v for k, v in cells.items()},
    )


def execute(entries, blob, norm):
    m = profile(entries)
    init = seed(m)
    z = m.Heads(init, blob, norm).run()
    # Reuse the four index-based source and footprint checks. The fifth
    # historical check compares link addresses specific to the older image.
    # The candidate link and transfer checks below use its own ELF.
    source = result(z)
    facts = {
        k: source[k]
        for k in (
            "all_3072_rotated_words",
            "each_output_written_once",
            "all_128_coefficients_once_per_head",
            "all_1024_value_words_preserved",
        )
    }
    facts["all_24_candidate_returns"] = (
        z.calls == [link - 4 for link in m.LINKS] and z.pc == m.END
    )
    facts["post_head_registers"] = z.sp == stack(0) and all(
        z.x[i] == v
        for i, v in [
            (19, Address("obj")),
            (21, 4200),
            (22, Address("layer")),
            (23, 24680),
            (25, 2),
            (26, Address("index")),
            (27, Address("obj", 8296)),
            (28, stack(544)),
        ]
    )
    facts["post_head_live_slots"] = all(
        z.slots[stack(k), 8] == v
        for k, v in [
            (16, Address("logits")),
            (88, Address("obj", 40)),
            (104, Address("obj", 8296)),
            (112, 262144),
            (120, Address("obj", 16488)),
            (152, Address("position")),
            (168, Address("obj", 32872)),
            (176, Address("obj", 20584)),
            (184, Address("layer")),
            (192, Address("model", WEIGHTS)),
            (200, 2),
            (240, 2),
            (248, Address("model", WEIGHTS + 0x800800)),
            (256, 4194304),
        ]
    )
    facts["full_layer_flag"] = z.slots[stack(164), 4] == 0
    return z, facts
