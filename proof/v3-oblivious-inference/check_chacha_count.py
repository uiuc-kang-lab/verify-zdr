"""Relational count and address audit for the enrolled AVX2 ChaCha20 block routines."""
import re

from check_cache import instructions
from check_wipe import block

# These AVX2 operations never write flags, choose control flow or use a vector
# lane as an address. Ordinary vector memory operands use scalar addresses.
VECTOR = set("""vbroadcasti128 vinserti128 vmovd vmovdqa vmovdqu vpaddd vperm2i128
    vpor vpshufb vpshufd vpshufhw vpshuflw vpslld vpsrld vpxor vzeroupper""".split())


def audit(code, single):
    start = min(code)
    # The entire scalar program. Public arguments are state and block buffer
    # addresses; the bulk descriptor holds input, output and the public block
    # count. It is disjoint from writable state, output and stack scratch.
    # Branch targets below are relative to this enrolled function's entry.
    if single:
        scalar = [
            "mov $0xa,%eax", "dec %rax", "jne +50", "inc %eax",
            "mov %eax,0x30(%rdi)", "ret",
        ]
    else:
        scalar = [
            "sub $0xc8,%rsp", "mov (%rsi),%rcx", "mov 0x8(%rsi),%r8", "mov 0x10(%rsi),%rdx",
            "mov %rdx,%rsi", "shr $0x2,%rsi", "mov %edx,%eax", "and $0x3,%eax", "test %rsi,%rsi",
            "je +368", "xor %r9d,%r9d", "mov $0xa,%r10d", "dec %r10", "jne +b0",
            "mov %r9,%r10", "shl $0x8,%r10", "inc %r9", "cmp %r9,%rsi", "jne +80",
            "test %rax,%rax", "je +79f", "mov $0xa,%esi", "dec %rsi", "jne +3e0",
            "cmp $0x1,%eax", "je +748", "mov $0xa,%esi", "dec %rsi", "jne +510",
            "cmp $0x2,%eax", "jne +625", "jmp +748", "mov $0xa,%esi", "dec %rsi", "jne +640",
            "and $0xfffffffffffffffc,%rdx", "shl $0x6,%rdx", "lea (%r8,%rdx,1),%rsi",
            "add $0x20,%rsi", "shl $0x6,%eax", "add %rdx,%rcx", "add $0x20,%rcx",
            "xor %edx,%edx", "add $0x40,%rdx", "cmp %rdx,%rax", "jne +770",
            "add $0xc8,%rsp", "ret",
        ]
    actual = []
    for pc, (_, asm) in sorted(code.items()):
        op, _, operands = asm.partition(" ")
        if op in VECTOR:
            dest = operands.rsplit(",",1)[-1]
            if any("mm" in addr for addr in re.findall(r"\(([^()]*)\)", operands)):
                raise ValueError("vector-indexed ChaCha memory access")
            if re.fullmatch(r"%[a-z0-9]+",dest) and not re.fullmatch(r"%[xy]mm\d+",dest):
                # Only the final state counter crosses into the scalar bank.
                # Its value is stored at a fixed offset; no later branch or
                # memory address depends on it.
                if not single or pc != start+0x151:
                    raise ValueError("ChaCha data enters scalar control")
                block(code,pc,"vmovd %xmm0,%eax\ninc %eax\nmov %eax,0x30(%rdi)\nvzeroupper\nret")
            continue
        if re.fullmatch(r"(?:(?:data16|cs) )*nop[lw]? (?:0x0)?\(%r[a-z0-9]+(?:,%r[a-z0-9]+,1)?\)",asm) or asm == "nop":
            continue
        if op in ("je","jne","jmp"):
            target = int(operands,16)
            if target not in code:
                raise ValueError("ChaCha branch leaves the routine")
            asm = f"{op} +{target-start:x}"
        actual.append(asm)
    if actual != scalar:
        raise ValueError("different ChaCha scalar control or memory source")


def check(image):
    for single, ctx in ((True,"13WriteBlockCtx"), (False,"14ApplyBlocksCtx")):
        name, = (n for n in image.names.values() if "8chacha208backends4avx25inner" in n and ctx in n)
        code = instructions(image.path,name,"t")
        audit(code,single)
        changed = code.copy()
        if single:
            pc = min(code)+0x151
            block(code,pc,"vmovd %xmm0,%eax")
            changed[pc] = code[pc][0],"vmovd %xmm0,%edi"
            error_prefix = "different instruction:"
        else:
            pc = min(code)+0x33
            block(code,pc,"mov 0x10(%rsi),%rdx")
            changed[pc] = code[pc][0],"mov 0x10(%rdi),%rdx"
            error_prefix = "different ChaCha scalar control or memory source"
        try:
            audit(changed,single)
        except ValueError as error:
            if not str(error).startswith(error_prefix):
                raise
            continue
        raise ValueError("accepted a private scalar address or block count")
