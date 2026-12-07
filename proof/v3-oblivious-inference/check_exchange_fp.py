"""Bind floating-point initialization and exception masks to the enrolled guest worker."""
from pathlib import Path
from tempfile import TemporaryDirectory

from check_cache import instructions
from check_mailbox_float import check_masks
from check_specialized_initializer import worker_guard
from check_supervised_fp import explicit_writers
from check_timed_poll import dominates
from check_wipe import block


def formatter(path):
    # The only additional explicit control writers in this image are musl's
    # two x87 conversions. Each temporarily changes rounding, preserving masks.
    fmt = instructions(path,"fmt_fp","t")
    b = min(fmt)
    for save, setup, reg, byte, word, conversion, op in (
            (0x120,0x149,"eax","ah","ax",0x158,"fistpll"),
            (0x3c8,0x3d0,"edx","dh","dx",0x41a,"fistpl")):
        after_save = block(fmt,b+save,"fnstcw 0x4e(%rsp)")
        pc = b+setup
        end = block(fmt,pc,f"""movzwl 0x4e(%rsp),%{reg}
or $0xc,%{byte}
mov %{word},0x4c(%rsp)""")
        site = b+conversion
        block(fmt,site,f"fldcw 0x4c(%rsp)\n{op} 0x8(%rsp)\nfldcw 0x4e(%rsp)")
        dominates(fmt,site,(b+save,after_save))
        while pc != end:
            nxt = fmt[pc][0]
            dominates(fmt,site,(pc,nxt))
            pc = nxt
    # Inventory direct accesses to the two frame slots. Like the worker
    # guard, this uses ordinary calls and the live frame remaining intact.
    references = [asm for _,asm in fmt.values() if "0x4c(%rsp)" in asm or "0x4e(%rsp)" in asm]
    assert len(references) == 10


def check(image):
    call, branch, valid, init, generate = worker_guard(image.path,check_decode=True)
    inventory = explicit_writers(image.path,init)
    assert inventory["decoded_bytes"] == 738980
    assert inventory["fmt_fp_x87_writes"] == 4
    formatter(image.path)
    check_masks()
    # Initialization sets the x87 exception masks, precision and rounding.
    # The optional rounding change in the two libc conversions preserves all
    # six masks. FNCLEX clears pending x87 exceptions after the control write.
    assert 0x037f & 63 == (0x037f | 0x0c00) & 63 == 63

    text_start, _, file_offset = image.sections[".text"]
    def near_jcc(pc, target):
        return b"\x0f\x84" + (target-(pc+6)).to_bytes(4,"little",signed=True)
    # A previous receive error normally goes straight to teardown. Redirect
    # that existing conditional edge across initialization to the decode call.
    decode = generate-0x20
    escape = call-0x1e
    mutations = [
        (init+5, b"\x80\x1f", b"\x00\x1f",
         "different instruction: movl $0x1f00,0x4(%rsp)"),
        (init+14, b"\x7f\x03", b"\x7e\x03",
         "different instruction: movw $0x37e,0x2(%rsp)"),
        (valid+0x22, b"\x83\xe0\xc0", b"\x83\xe0\x80",
         "different instruction: and $0xffffff80,%eax"),
        (branch,b"\x0f\x84",b"\x0f\x85","different initializer failure branch"),
        (escape,near_jcc(escape,call+0x1dc),near_jcc(escape,decode),
         f"unguarded call at {generate:x}"),
    ]
    # Retain the positive guard but jump from its fallthrough to generation,
    # skipping request decode. The separate decode-before-generate obligation
    # must reject this even though the FP initialization result is true.
    success = branch + 6
    jump = b"\xe9" + (generate-success-5).to_bytes(4,"little",signed=True)
    mutations.append((success,b"\x4c\x89\x64\x24\x20",jump,f"unguarded call at {generate:x}"))
    with TemporaryDirectory() as directory:
        changed = Path(directory)/"guest"
        for pc, old, new, message in mutations:
            assert image.data(".text",pc,len(old)) == old
            i = pc - text_start + file_offset
            changed.write_bytes(image.raw[:i]+new+image.raw[i+len(old):])
            try:
                worker_guard(changed,check_decode=True)
            except ValueError as exc:
                if str(exc) != message:
                    raise
            else:
                raise ValueError("accepted altered worker floating-point gate")
        # Change the readback into another control writer. Exercise the
        # whole-executable inventory independently of the initializer pattern.
        pc = valid + 0x19
        assert image.data(".text",pc,3) == b"\x0f\xae\x18"
        i = pc - text_start + file_offset
        changed.write_bytes(image.raw[:i] + b"\x0f\xae\x10" + image.raw[i+3:])
        try:
            explicit_writers(changed,init)
        except ValueError as exc:
            if str(exc) != "different explicit floating-point control writers":
                raise
        else:
            raise ValueError("accepted additional MXCSR writer")
