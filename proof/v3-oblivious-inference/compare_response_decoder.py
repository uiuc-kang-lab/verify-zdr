"""Transfer native inference checks across the integer-divider and gated Nitro ELFs."""
import argparse
import json
import hashlib
from pathlib import Path
import re
import struct

from check_response_release import SERVICE as GATED
from check_service_div import SERVICE as INTEGER
from check_sqrt import disassemble, output
from check_cache import instructions
from check_wipe import block
from compare_stack_wipe import symbols, relocations


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Image:
    def __init__(self, path, expected):
        self.path = path
        self.raw = path.read_bytes()
        if digest(self.raw) != expected:
            raise ValueError("different inference ELF")
        self.names = symbols(path)
        self.slots = relocations(path)
        self.sections = {}
        for row in output("objdump", "-h", path).splitlines():
            fields = row.split()
            if len(fields) >= 6 and fields[1] in {".text", ".rodata", ".data.rel.ro"}:
                size, start, offset = (int(fields[i],16) for i in (2,3,5))
                self.sections[fields[1]] = (start, size, offset)
        self.functions = {}
        self.entries = {}
        self.references = {}
        for row in output("nm","-S",path).splitlines():
            fields = row.split()
            if len(fields) == 4:
                addr,_,kind,name = fields
                if kind in {"T","t"} and "18confined_inference" in name:
                    self.functions[name] = kind
                    self.entries[name] = int(addr,16)
        self.edges = set()

    def data(self, section, address, length):
        start, size, offset = self.sections[section]
        at = address-start
        if not 0 <= at <= size-length:
            raise ValueError(f"reference outside {section} at {address:x}")
        return self.raw[offset+at:offset+at+length]

    def reference(self, op, target, name, site):
        if target in self.names:
            self.edges.add(self.names[target])
            return ("function",self.names[target])
        if target in self.slots:
            linked = self.slots[target]
            if linked in self.names:
                self.edges.add(self.names[linked])
                return ("function slot",self.names[linked])
            if op != "lea":
                raise ValueError("unclassified indirect data")
            ptr, length, line, column = struct.unpack("<QQII",self.data(".data.rel.ro",target,24))
            if linked != ptr or not 0 < length <= 1024:
                raise ValueError("invalid Rust source location")
            return ("location",self.data(".rodata",ptr,length),line,column)
        if op == "lea" and "16response_release" in name and "14ResponseStream" in name:
            for message in (b"response deadline overflow", b"response gate unavailable",
                            b"read exceeds request slice", b"unexpected read before response"):
                if self.data(".rodata",target,len(message)) == message:
                    return ("message",message)
        if op == "lea" and name.endswith("7Decoder4step") and site in (0x18c,0x1ab,0x1b0):
            return ("rotary table",digest(self.data(".rodata",target,262144*4)))
        if op not in {"addss","movd","movss","mulss","ucomiss","andps","xorps","subss"}:
            raise ValueError(f"unclassified {op} reference at {target:x}")
        return ("constant",self.data(".rodata",target,16 if op.endswith("ps") else 4))

    def instructions(self, name, kind=None):
        start,end,code = disassemble(self.path,name,kind_expected=kind or self.functions[name])
        view = []
        for pc,(nxt,asm) in code.items():
            instruction,_,comment = asm.partition("#")
            op,*rest = instruction.split(maxsplit=1)
            args = rest[0].split(" <")[0].strip() if rest else ""
            ref = None
            if "(%rip)" in args:
                disp, = re.findall(r"(-?0x[0-9a-f]+)\(%rip\)",args)
                target = nxt+int(disp,16)
                if target != int(comment.split()[0],16):
                    raise ValueError("inconsistent instruction-relative reference")
                self.references[name,pc-start] = target
                ref = self.reference(op,target,name,pc-start)
                args = args.replace(disp+"(%rip)","REF")
            elif (op.startswith("j") or op == "call") and not args.startswith("*"):
                dest = int(args,16)
                if start <= dest < end:
                    if dest not in code:
                        raise ValueError("branch into instruction")
                    ref = ("local",dest-start)
                else:
                    ref = ("function",self.names[dest])
                    self.edges.add(self.names[dest])
                args = "REF"
            view.append((pc-start,nxt-pc,op,args,ref))
        return view

    def primitive(self, name, size):
        entry, = (addr for addr,n in self.names.items() if n == name)
        return self.data(".text",entry,size)


def handler(image):
    code = instructions(image.path,image.names[0x14490],"t")
    # Rust passed (producer, request ptr, request len, output ptr, output len).
    # Follow the complete straight-line accepted body, including stack slots.
    block(code,0x144a1,"""xor $0x41c,%rdx
mov %r8,%rax
xor $0x10,%rax
or %rdx,%rax
jne 145a8
mov %rdi,%r15
xorps %xmm0,%xmm0
movaps %xmm0,0x20(%rsp)
lea 0x48(%rsp),%rdi
mov $0x41c,%edx
mov %rcx,0x18(%rsp)
call *0x5b59f8(%rip)
mov 0x11068(%r15),%rbx
mov 0x11070(%r15),%r12
mov 0x11078(%r15),%rax
mov %rax,0x10(%rsp)
lea 0x464(%rsp),%r13
xor %r14d,%r14d
lea 0x8f956(%rip),%rbp
mov $0x414,%edx
mov %r13,%rdi
xor %esi,%esi
call *%rbp
lea 0x48(%rsp),%rdi
mov %r13,%rsi
call *0x5b5462(%rip)
mov %dl,0x7(%rsp)
lea 0x38(%rsp),%rdi
mov %r15,%rsi
mov %r13,%rdx
mov %rax,%rcx
mov %rbx,%r8
mov %r12,%r9
call *0x5b5a7c(%rip)
mov $0x414,%edx
mov %r13,%rdi
xor %esi,%esi
call *%rbp
mov 0x10(%rsp),%rax
mov (%rax),%eax
mov %eax,0x8(%rsp)
movl $0x2000,0xc(%rsp)
lea 0x8(%rsp),%rdi
mov $0x1,%esi
xor %edx,%edx
call *0x5b52b3(%rip)
test %eax,%eax
setns %al
movzwl 0xe(%rsp),%ecx
test $0x2038,%ecx
sete %cl
and 0x7(%rsp),%cl
and %al,%cl
movzbl %cl,%esi
lea 0x20(%rsp),%rdx
lea 0x38(%rsp),%rdi
call *0x5b52af(%rip)
movaps 0x20(%rsp),%xmm0
mov 0x18(%rsp),%rax
movups %xmm0,(%rax)
jmp 145c1""")
    for addr,suffix in ((0x5c9ed0,"memcpy"),(0x5c9980,"14decode_request"),
                        (0x5c9fb8,"8generate"),(0x5c9820,"poll"),(0x5c9848,"12encode_reply")):
        if not image.names[image.slots[addr]].endswith(suffix):
            raise ValueError("different handler call")
    if image.names[0x144fd+7+0x8f956] != "memset":
        raise ValueError("different scratch wipe")
    block(instructions(image.path,image.names[0x1b640],"t"),0x1b981,"call 14490")
    block(code,0x145c1,"""mov $0x10,%edx
mov %r14,%rax
add $0x878,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def check(old,new):
    before,after = Image(old,INTEGER),Image(new,GATED)
    evaluator, = [n for n in before.functions if "7v3_wire8evaluate" in n]
    before.functions.pop(evaluator)
    sites = compare_inference(before,after)
    handler(after)
    print(f"{len(before.functions)} inference symbols, {sites} distinct instruction sites, "
          "rotary table, source locations, linked memcpy and memset match")
    print("Other external edges:", *sorted(before.edges-before.functions.keys()-{"memcpy","memset"}),sep="\n")


def compare_inference(before,after):
    if len(before.functions) != 15 or before.functions != after.functions:
        raise ValueError("different inference function inventory")
    sites = set()
    for name in sorted(before.functions):
        left,right = before.instructions(name),after.instructions(name)
        if left != right:
            raise ValueError(f"different instructions in {name}: "+
                             str(next((p for p in zip(left,right) if p[0]!=p[1]),"length")))
        # reset and Drop are aliases of one function.
        start = before.entries[name]
        sites.update(start+row[0] for row in left)
    # One public rebasing for all static references, including distinct
    # locations holding identical words and shared GOT slots.
    pairs = {(old_addr,after.references[site]) for site,old_addr in before.references.items()}
    if len(pairs) != len({x for x,_ in pairs}) or len(pairs) != len({y for _,y in pairs}):
        raise ValueError("inconsistent static-address correspondence")
    for name,size in (("memset",196),("memcpy",50)):
        if before.primitive(name,size) != after.primitive(name,size):
            raise ValueError("different "+name)
    return len(sites)


def check_recipient(previous, service, profile):
    here = Path(__file__).resolve().parent
    def pin(name):
        return json.loads((here / f"{name}-recipient-image.json").read_bytes())["service"]["sha256"]

    before = Image(previous, pin("uniform-publication"))
    after = Image(service, pin(profile))
    sites = compare_inference(before, after)
    if sites != 3926:
        raise ValueError("unexpected number of guest inference instruction sites")
    print(f"{len(before.functions)} inference symbols and {sites} relocated instruction sites matched")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("--recipient", choices=("uniform-qualification", "uniform-unpack"),
                     help="compare the hardened service with the enrolled uniform-publication service")
    args=cli.parse_args()
    if args.recipient:
        check_recipient(args.previous,args.service,args.recipient)
    else:
        check(args.previous,args.service)
