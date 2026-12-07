"""Replay encode_composed with symbolic buffers and all possible normalized lengths."""
from dataclasses import dataclass
import re

from check_record_address_flow import register, width
from check_tokenizer_memory_calls import resolver_slots


@dataclass(frozen=True)
class Address:
    region: str
    offset: int = 0

    def plus(self, n):
        assert isinstance(n,int)
        return Address(self.region,self.offset+n)


def cells(value, size):
    if isinstance(value,int):
        return list((value % (1 << (8*size))).to_bytes(size,"little"))
    return [(value,size,i) for i in range(size)]


class Memory:
    def __init__(self):
        self.data = {}

    def store(self, ptr, size, value):
        for i,byte in enumerate(cells(value,size)):
            self.data[ptr.plus(i)] = byte

    def load(self, ptr, size):
        data = [self.data.get(ptr.plus(i)) for i in range(size)]
        if all(isinstance(b,int) for b in data):
            return int.from_bytes(data,"little")
        if data[0] is not None and isinstance(data[0],tuple):
            value = data[0][0]
            if data == cells(value,size):
                return value
        return None

    def expect(self, ptr, size, value):
        assert self.load(ptr,size) == value, (ptr,size,value)


def check(image, code, body, *, admitted=False):
    stack = Address("stack")
    result, chars, raw, output = map(Address,("result","chars","raw","output"))
    stack_at = stack.plus
    normalized = "private normalized length"
    used = "private token count"
    frame = 0x3a58 if admitted else 0x39d8
    mem = Memory()
    mem.store(stack_at(frame+8),8,output)
    mem.store(stack_at(frame+16),8,261)
    mem.store(stack_at(frame),8,"return address")
    callee_saved = ("rbp","rbx","r12","r13","r14","r15")
    regs = {r:"incoming "+r for r in callee_saved}
    regs.update(rsp=stack_at(frame),rdi=result,rsi=chars,rdx=261,
                rcx="private scalar count",r8=raw,r9=261)
    resolvers = resolver_slots(image)
    if admitted:
        layout = (0x100,0x930,0xd48,0x29d8,0x1988,0x21b0,0xd0)
        normalizer = "22fixed_normalized_bytes8admitted"
    else:
        layout = (0x70,0x8b0,0xcc8,0x1908,0x2958,0x3180,0x40)
        normalizer = "22fixed_normalized_bytes7bounded"
    slots, ids, pairs, markers, categories, schedule, full = map(stack_at, layout)
    targets = {min(code(suffix)):name for name,suffix in (
        ("normalize",normalizer), ("classify","14category_cache4fill"),
        ("recognize","15added_positions4fill"), ("schedule","16segment_schedule5build"),
        ("pack","12ordered_pack4pack"), ("reduce","16record_segmenter6PinnedEBa_"),
        ("serialize","19record_piece_merges9write_ids"))}
    calls = []
    def arguments(*values):
        actual = tuple(regs.get(r) for r in ("rdi","rsi","rdx","rcx","r8","r9")[:len(values)])
        assert actual == values, (actual,values)

    def call(name):
        calls.append(name)
        retval = None
        if name=="normalize":
            if admitted:
                arguments(chars,261,"private scalar count",raw,261)
                retval = normalized
            else:
                arguments(result,chars,261,"private scalar count",raw,261)
                mem.store(result,1,0)
                mem.store(result.plus(8),8,normalized)
            # Enrolled-table success on formatted canonical text, and the
            # verified bounded emitter's length and capacity postconditions.
            mem.store(raw,261,"normalized allocation")
        elif name=="classify":
            arguments(raw,261,categories)
            mem.expect(raw,261,"normalized allocation")
            mem.store(categories,261*8,"category rows")
        elif name=="recognize":
            arguments(raw,261,normalized,markers)
            mem.expect(raw,261,"normalized allocation")
            mem.store(markers,261*16,"added rows")
        elif name=="schedule":
            arguments(markers,normalized,schedule)
            mem.expect(markers,261*16,"added rows")
            mem.store(schedule,261*8,"schedule rows")
        elif name=="pack":
            arguments(raw,261,full,schedule,slots)
            mem.expect(raw,261,"normalized allocation")
            mem.expect(categories,261*8,"category rows")
            mem.expect(schedule,261*8,"schedule rows")
            for i,field in enumerate((raw,normalized,categories,normalized,categories,0)):
                mem.expect(full.plus(8*i),8,field)
            for i in range(262):
                mem.expect(slots.plus(8*i),8,261)
            mem.store(slots,262*8,"packed tokens")
        elif name=="reduce":
            arguments(1,slots,pairs)
            mem.expect(slots,262*8,"packed tokens")
            for i in range(261):
                mem.expect(pairs.plus(12*i),8,0)
                mem.expect(pairs.plus(12*i+8),1,0)
            mem.store(slots,262*8,"reduced tokens")
            mem.store(pairs,261*12,"reducer scratch")
        elif name=="serialize":
            arguments(slots,ids)
            mem.expect(slots,262*8,"reduced tokens")
            mem.store(ids,261*4,"serialized IDs")
            retval = used
        elif name=="memset_ifunc":
            dest, fill, size = (regs.get(r) for r in ("rdi","rsi","rdx"))
            assert fill==0 and (dest,size) in ((ids,1044),(schedule,2088),(categories,2088))
            mem.store(dest,size,0)
        elif name=="__new_memcpy_ifunc":
            arguments(output,ids,1044)
            mem.expect(ids,1044,"serialized IDs")
            mem.store(output,1044,"serialized IDs")
        else:
            raise ValueError(f"unknown emission callee {name}")
        # SysV callees may overwrite the caller's entire red zone.
        mem.store(regs["rsp"].plus(-128),128,None)
        for r in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","xmm0"):
            regs.pop(r,None)
        regs["rax"] = retval

    pc = min(body)
    pred = None
    for count in range(1,4001):
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        operands = re.split(r",(?![^()]*\))",args)
        def address(arg):
            match = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),1)?\)",arg)
            assert match, arg
            off = int(match[1] or "0",16)
            if match[2]=="%rip":
                return Address("image",nxt+off)
            base = regs.get(register(match[2]))
            assert isinstance(base,Address), (pc,asm,base)
            if match[3]:
                index = regs.get(register(match[3]))
                assert isinstance(index,int), (pc,asm,index)
                off += index
            return base.plus(off)

        def read(arg, size):
            if arg.startswith("$"):
                return int(arg[1:],16)
            if arg.startswith("%"):
                value = regs.get(register(arg))
                if isinstance(value,int):
                    return value % (1 << (8*size))
                return value if size==8 or arg=="%xmm0" else None
            ptr = address(arg)
            if ptr.region=="image":
                if ptr.offset in resolvers:
                    assert size==8
                    return resolvers[ptr.offset]
                return int.from_bytes(image.data(".rodata",ptr.offset,size),"little")
            assert ptr.region=="stack" and 0<=ptr.offset<=frame+24-size or (
                ptr.region=="result" and 0<=ptr.offset<=16-size)
            return mem.load(ptr,size)

        def write(arg,size,value):
            if arg.startswith("%"):
                assert size>=4
                regs[register(arg)] = value
            else:
                dest = address(arg)
                assert dest.region=="stack" and 0<=dest.offset<=frame-size or (
                    dest.region=="result" and 0<=dest.offset<=16-size)
                mem.store(dest,size,value)

        if "nop" in asm:
            pass
        elif op=="push":
            regs["rsp"] = regs["rsp"].plus(-8)
            mem.store(regs["rsp"],8,read(args,8))
        elif op=="pop":
            write(args,8,mem.load(regs["rsp"],8))
            regs["rsp"] = regs["rsp"].plus(8)
        elif op=="ret":
            assert regs["rsp"]==stack_at(frame) and regs["rax"]==result
            mem.expect(stack_at(frame),8,"return address")
            assert all(regs[r]=="incoming "+r for r in callee_saved)
            mem.expect(output,1044,"serialized IDs")
            for ptr,size in ((ids,1044),(categories,2088),(schedule,2088)):
                mem.expect(ptr,size,0)
            mem.expect(result,1,0)
            mem.expect(result.plus(8),8,used)
            assert calls == ["normalize","memset_ifunc","classify","recognize","memset_ifunc","schedule",
                             "memset_ifunc","pack","reduce","serialize","__new_memcpy_ifunc",
                             "memset_ifunc","memset_ifunc","memset_ifunc"]
            return count
        elif op=="lea":
            write(operands[1],8,address(operands[0]))
        elif op.startswith("mov"):
            src,dst = operands
            sizes = {"movaps":16,"movq":8,"movl":4,"movb":1,"movzbl":1}
            size = sizes.get(op)
            if size is None:
                assert op=="mov"
                size = width(dst if dst.startswith("%") else src)
            write(dst,4 if op=="movzbl" else size,read(src,size))
        elif op in ("add","sub","or","xor"):
            src,dst = operands
            size = width(dst)
            a,b = read(dst,size),read(src,size)
            if op=="xor" and src==dst:
                value = 0
            elif isinstance(a,Address) and op in ("add","sub"):
                value = a.plus(b if op=="add" else -b)
            else:
                assert isinstance(a,int) and isinstance(b,int), (pc,asm)
                value = {"add":a+b,"sub":a-b,"or":a|b,"xor":a^b}[op] % (1 << (8*size))
            write(dst,size,value)
            pred = (value,0) if op in ("or","xor") else None
        elif op in ("test","cmp","cmpb"):
            src,dst = operands
            size = 1 if op=="cmpb" else width(dst)
            a,b = read(dst,size),read(src,size)
            if op=="test":
                assert isinstance(a,int) and isinstance(b,int)
                pred = (a&b,0)
            else:
                pred = (a,b)
        elif op.startswith("j"):
            take = True
            if op!="jmp":
                a,b = pred
                if a==normalized:
                    assert (op,b) in (("ja",261),("jae",262))
                    take = False
                else:
                    assert isinstance(a,int) and isinstance(b,int)
                    take = {"jne":a!=b,"ja":a>b,"jae":a>=b}[op]
            if take:
                nxt = int(args,16)
        elif op=="call":
            name = read(args[1:],8) if args.startswith("*") else targets[int(args,16)]
            call(name)
            pred = None
        else:
            raise ValueError(f"unmodeled emission instruction {asm}")
        pc = nxt
    raise ValueError("emission caller exceeded its instruction bound")
