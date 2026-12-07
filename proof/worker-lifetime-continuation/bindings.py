"""Typed memory/ABI edges connecting actual native owners, drops and error allocation."""
from pathlib import Path
import struct

import triton
from machine import decode, part, require, sequence, text


def loader_zero(image, addr, length):
    pos=struct.unpack_from("<Q",image,32)[0]
    size,count=struct.unpack_from("<HH",image,54)
    rows=[struct.unpack_from("<IIQQQQQQ",image,pos+i*size) for i in range(count)]
    matches=[r for r in rows if r[0:2]==(1,6) and r[3]+r[5]<=addr and addr+length<=r[3]+r[6]]
    require(len(matches)==1,"default mutable cell is not ELF zero fill")


def copy_constructor(image):
    base, identity = 0x2000000, 0x2400000
    ctx=triton.TritonContext(triton.ARCH.AARCH64)
    r=ctx.registers
    for register,value in ((r.sp,base),(r.x19,identity),(r.x20,0x2600000)):
        ctx.setConcreteRegisterValue(register,value)
    src=base+0x570
    variables=[ctx.symbolizeMemory(triton.MemoryAccess(src+i,1),f"provider_{i}") for i in range(56)]
    raw=part(image,0xB057C0,0x68)
    for pc in range(0xB057C0,0xB05824,4):
        if pc==0xB057C4:  # success arm of the checked constructor
            sequence(decode(raw,0xB057C0),pc,["cbz x8, #0xb05920"],"success Option guard")
            continue
        ins=triton.Instruction(pc,raw[pc-0xB057C0:pc-0xB057C0+4])
        require(ctx.processing(ins)==triton.EXCEPTION.NO_FAULT and
                ctx.getConcreteRegisterValue(r.pc)==pc+4,"constructor slot copy")
    ast=ctx.getAstContext()
    out=[ctx.getMemoryAst(triton.MemoryAccess(base+0x48+i,1)) for i in range(56)]
    require(not ctx.isSat(ast.lor([o != ast.variable(v) for o,v in zip(out,variables)])),
            "constructor changed provider bytes")
    return 56


def bind(image, relro):
    def block(p,lines,reason):
        sequence(decode(part(image,p,4*len(lines)),p),p,lines,reason + f" at {p:#x}")
    def words(p,n):
        return struct.unpack("<"+"Q"*n,relro(image,p,n*8,6,relro=True))
    resolver=words(0xBABC88,7)
    require(resolver==(0,0,1,0xB13C9C,0xB13C94,0xB13D10,0xB13D18),"wrong NSM resolver")
    block(0xB057A8,["adr x1, #0xbabc88","add x8, sp, #0x570","mov w0, #1",
                     "mov x24, x3","mov x20, x2","bl #0xb41254"],"resolver construction")
    block(0xB41270,["ldr x9, [x1, #0x18]","mov x19, x1","mov x20, x0",
                    "mov x25, x8","blr x9","cbz x0, #0xb413ac","ldr x8, [x19, #0x20]",
                    "mov x21, x0", "mov x22, x1"],"RNG fat pointer")
    block(0xB412A0,["blr x8","cbz x0, #0xb413b4","mov x23, x0","mov x24, x1",
                    "bl #0xb418e4","ldr x8, [x19, #0x30]","mov x26, x0"],"DH and concrete hash")
    block(0xB412C8,["blr x8","cbz x0, #0xb413c4","ldr x8, [x24, #0x18]",
                    "mov x28, x0","mov x0, x23","mov x27, x1"],"cipher fat pointer")
    block(0xB41480,["stp x21, x22, [x25]","mov x0, x20","mov x1, x19",
                    "stp x23, x24, [x25, #0x10]","stp x26, x28, [x25, #0x20]",
                    "str x27, [x25, #0x30]"],"boxed provider layout")
    for pc,addr in ((0xB13CF4,0xBAC520),(0xB431B4,0xBAE3E8),(0xB432EC,0xBAE4F8)):
        block(pc,[f"adr x1, #{hex(addr)}"],"returned trait table")
    block(0xB13C94,["mov w0, #1","b #0xb43178"],"selected DH resolver")
    block(0xB13D18,["mov w0, #1","b #0xb432b0"],"selected cipher resolver")
    expected=((0xBAC520,0xB13720,8,4),(0xBAE3E8,0xB41860,64,1),(0xBAE4F8,0xB417DC,32,1))
    for p,drop,size,align in expected:
        require(words(p,3)==(drop,size,align),"different resolved destructor")
    for pc,size in ((0xB41860,32),(0xB41940,112),(0xB417DC,32),(0xB06270,64)):
        base="x19" if pc==0xB06270 else "x0"
        for i in range(size):
            operand=f"[{base}]" if i==0 else f"[{base}, #{hex(i)}]" if i>=10 else f"[{base}, #{i}]"
            block(pc+4*i,["strb wzr, "+operand],"private wipe destination")
    # The method and layout word uses at every indirect callback and free.
    for pc,lines in [
        (0xB0638C,["ldp x20, x21, [x0]","mov x19, x0","ldr x8, [x21]","cbz x8, #0xb063a4",
                   "mov x0, x20","blr x8","ldr x1, [x21, #8]","cbz x1, #0xb063b8","ldr x2, [x21, #0x10]",
                   "mov x0, x20","bl #0xb0f1d8"]),
        (0xB063B8,["ldp x20, x21, [x19, #0x10]","ldr x8, [x21]","cbz x8, #0xb063cc","mov x0, x20","blr x8",
                   "ldr x1, [x21, #8]","cbz x1, #0xb063e0","ldr x2, [x21, #0x10]","mov x0, x20","bl #0xb0f1d8"]),
        (0xB063E0,["ldr x20, [x19, #0x20]","mov x0, x20","bl #0xb41940","mov x0, x20",
                   "mov w1, #0x70","mov w2, #8","bl #0xb0f1d8","ldp x19, x20, [x19, #0x28]","ldr x8, [x20]",
                   "cbz x8, #0xb06410","mov x0, x19","blr x8","ldr x1, [x20, #8]","cbz x1, #0xb06430",
                   "ldr x2, [x20, #0x10]","mov x0, x19"]),
        (0xB05DA4,["add x0, sp, #0x570","bl #0xb06258"]),
        (0xB05D38,["ldr x20, [sp, #0x28]","mov w19, w0","add x0, sp, #0x570","bl #0xb06258",
                   "mov w0, w19","b #0xb05aa8"]),
        (0xB06264,["mov x19, x0","add x0, x0, #0xe0","bl #0xb0637c"]),
        (0xB05D00,["ldrb w0, [sp, #0x449]","b #0xb05d38"]),
        (0xB05D18,["ldr x0, [sp, #0x138]","mov x1, x23","mov x2, x24","mov w3, #0xf01a","bl #0xb06554"]),
        (0xB05D2C,["mov w8, #0xff","bics wzr, w8, w0","b.eq #0xb05d50"]),
        (0xB05D54,["ldr x1, [sp, #0x138]","add x0, sp, #0x448","sub x2, x29, #0x30","mov w3, #0x20",
                   "mov w4, #0x20","stp q0, q0, [x29, #-0x30]","bl #0xb06440","ldrb w8, [sp, #0x448]",
                   "cbnz w8, #0xb05d00"]),
        (0xB05B78,["ldr x8, [sp, #0x48]","cbz x8, #0xb05b8c"]),
        (0xB05AA8,["ldr x28, [sp, #0x38]","bl #0xb13848","mov x24, x0"]),
        (0xB05DAC,["ldr x20, [sp, #0x28]","ldr x28, [sp, #0x38]","mov x24, xzr"]),
        (0xB05B8C,["mov x0, x24","add sp, sp, #0x820"]),
        (0xB05AC8,["mov x8, x22","subs x27, x27, #1","strb wzr, [x8]","add x8, x8, #1","b.ne #0xb05acc"]),
        (0xB05ADC,["ldr x1, [sp, #0x120]","cbz x1, #0xb05b10","mov x8, xzr","mov x9, x8",
                   "add x8, x8, #1","cmp x1, x8","strb wzr, [x22, x9]","b.ne #0xb05ae8"]),
        (0xB05B14,["mov x8, x21","subs x26, x26, #1","strb wzr, [x8]","add x8, x8, #1","b.ne #0xb05b18"]),
        (0xB05B28,["ldr x1, [sp, #0x108]","cbz x1, #0xb05b58","mov x8, xzr","mov x9, x8",
                   "add x8, x8, #1","cmp x1, x8","strb wzr, [x21, x9]","b.ne #0xb05b34"]),
        (0xB13720,["ldr w0, [x0]","b #0xb14290"]),
        (0xB142A4,["adrp x8, #0xbb0000","cmn w0, #1","ldr x8, [x8, #0xa90]","b.eq #0xb14330",
                   "str w0, [sp, #4]", "ldr x8, [x8]","cbz x8, #0xb143ac"]),
        (0xB14330,["ldr x8, [x8]","cmp x8, #4","b.lo #0xb143ac"]),
        (0xB85E84,["dmb ish","adrp x1, #0xbc2000","ldr w1, [x1, #0x110]","cbnz w1, #0xb85ea4"]),
        (0xB8FBF0,["mov x0, #0x39","bl #0xb8dab0"]),
        (0xB8DEAC,["mov x19, x0","mrs x20, tpidr_el0","ldurb w8, [x20, #-0x98]",
                   "sub x0, x20, #0xc8","ands w8, w8, #0xff","b.eq #0xb8ded0",
                   "cmp x19, #0x39","ccmp w8, #1, #4, ne","b.eq #0xb8df20"]),
        (0xB8DEE0,["mov x3, x2","mov x2, x1","mov x1, x19","bl #0xb8e068",
                   "cmp x19, #0x39","ccmn x0, #4, #0, ne","b.ne #0xb8df40"]),
        (0xB8E068,["ldr w0, [x0]","cbnz w0, #0xb8e094","mov x8, x1"]),
        (0xB8DF20,["mov x0, x1","mov x8, x19","mov x1, x2","mov x2, x3","mov x3, x4",
                   "mov x4, x5","mov x5, x6","svc #0"]),
        (0xB8E070,["mov x8, x1","mov x0, x2","mov x1, x3","mov x2, x4","mov x3, x5",
                   "mov x4, x6","mov x5, x7","svc #0","ret"]),
        (0xB13848,["adrp x1, #0x5ec000","add x1, x1, #0xe26","mov w0, #0x2a",
                   "mov w2, #0x1b","b #0xb4f580"]),
        (0xB4F590,["mov x19, x2","mov w21, w0","cbz x2, #0xb4f604","mov x22, x1",
                   "bl #0xb0f1e4","mov x0, x19","mov w1, #1","bl #0xb0f1d4","cbz x0, #0xb4f62c",
                   "mov x1, x22","mov x2, x19","mov x20, x0","bl #0xb8d220","bl #0xb0f1e4",
                   "mov w0, #0x18","mov w1, #8","bl #0xb0f1d4","cbz x0, #0xb4f61c"]),
        (0xB9062C,["mov w0, #0x28","mov w1, #8","bl #0xb0f1d4","cbz x0, #0xb90660"]),
        (0xB91A98,["add x0, x0, #1","ret"]),
        (0xB0D384,["mov x23, x0","mov w0, #8","bl #0xb0c824"]),
        (0xB0C834,["bl #0xb0f1e4","mov x0, x19","mov w1, #8","bl #0xb0f1d4","cbz x0, #0xb0c854"]),
        (0xB0F1D4,["b #0xb5ad3c"]), (0xB86F00,["b #0xb88380"]),
        (0xB8D220,["add x4, x1, x2","add x5, x0, x2","cmp x2, #0x80","b.hi #0xb8d320",
                   "cmp x2, #0x20","b.hi #0xb8d2b0","cmp x2, #0x10","b.lo #0xb8d254",
                   "ldp x6, x7, [x1]","ldp x12, x13, [x4, #-0x10]","stp x6, x7, [x0]",
                   "stp x12, x13, [x5, #-0x10]","ret"]),
    ]:
        block(pc,lines,"native cleanup binding")
    require(words(0xBB0A90,1)==(0xBC1800,),"different logger cell")
    loader_zero(image,0xBC1800,8)
    loader_zero(image,0xBC2110,4)
    return {"ordinary_provider_words_copied_bytes":copy_constructor(image),
            "logger_level_zero_at_load":True,"aio_count_zero_at_load":True,
            "default_log_level_address":"0xbc1800","aio_count_address":"0xbc2110",
            "resolved_drop_entries":{hex(p):hex(d) for p,d,_,_ in expected},
            "rng_dh_hash_cipher_allocation_sizes":[8,64,112,32],
            "allocator_requests_bytes":[27,24,40,8]}
