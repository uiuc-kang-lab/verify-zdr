"""Check the composed-character to token handoff in both packaged executables."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

from check_cache import instructions
from check_decomposition_native import compare_encoder
from check_wipe import block
from compare_response_decoder import Image

CLIENT = "d56eeba680b723364bfebc5a3cb8b8d8de254318f43803295c563125c56f97f9"
HELPER = "4a6e5d101ba501c47a850399e5967906d067e89c75de7a3f591383c9e5499f90"


def check(path, checksum):
    image = Image(path, checksum)

    def code(suffix):
        (name,) = [n for n in image.functions if re.search(suffix + r"(?:\.llvm\.[0-9]+)?$", n)]
        return instructions(path, name, image.functions[name])

    caller = code("15encode_selected")
    order = min(code("13ordered_batch9formatted"))
    compose = min(code("17fixed_composition7bounded"))
    join = code("13byte_emission15encode_composed")
    emit = code("13byte_emission4emit")
    bounded = min(code("22fixed_normalized_bytes7bounded"))
    driver = code("14byte_tokenizer6encode")
    j, e, c = min(join), min(emit), min(caller)
    block(caller,c+0x5a,f"""cmpl $0x1,(%rbx)
jne {c+0xaa:x}
cmp $0xa5,%rbp
setae %al
cmp $0x105,%r14
sete %cl
test %cl,%al
mov 0x40(%rsp),%rbx
je {c+0xe8:x}
lea 0x28(%rsp),%rdi
mov %rbx,%rcx
mov %rbp,%r8
call {order:x}
cmpb $0x1,0x28(%rsp)
jne {c+0x47e:x}""")
    block(caller,c+0x47e,f"""mov 0x30(%rsp),%rdx
mov %rbx,%rdi
mov %rbp,%rsi
call {compose:x}
mov %r15,0x8(%rsp)
mov 0x50(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0xd0(%rsp),%r8
call {j:x}
jmp {c+0x4ed:x}""")
    # The success edges move the pointer and length. The byte buffer is
    # untouched between the emitter return and entry to the token driver.
    block(emit,e+9,f"""mov %r9,%rbx
mov %r8,%r15
mov %rdi,%r14
mov %rsp,%rdi
call {bounded:x}
cmpb $0x1,(%rsp)
jne {e+0x32:x}""")
    block(emit,e+0x32,f"""mov 0x8(%rsp),%rsi
cmp %rbx,%rsi
ja {e+0x4d:x}
mov %r15,(%r14)
mov %rsi,0x8(%r14)
add $0x10,%rsp
pop %rbx
pop %r14
pop %r15
ret""")
    block(join,j+0x17,f"""call {e:x}
mov 0x10(%rsp),%rsi
test %rsi,%rsi
je {j+0x46:x}
mov 0x48(%rsp),%r8
mov 0x40(%rsp),%rcx
mov 0x18(%rsp),%rdx
mov %r15,(%rsp)
mov %rbx,%rdi
mov %r14,%r9
call {min(driver):x}""")
    piece = min(code("11byte_pieces6length"))
    bpe = min(code("12verified_bpe3bpe"))
    d = min(driver)
    block(driver,d+0x23b,f"call {piece:x}")
    end, call = driver[d+0x27f]
    target = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",call)
    if not target or image.slots.get(end+int(target[1],16)) != bpe:
        raise ValueError("wrong BPE entry")


def check_tokens(helper, previous):
    model = Path(__file__).resolve().parents[2] / "models/tokenizer"
    offsets = (model/"offsets.bin").read_bytes()
    data = (model/"bytes.bin").read_bytes()
    prompts = ["'ſ 'RE 've 'll", "  \r\n \n A!!", "界😀\0Ω９", "A\u0305\u0301", "\u1100\u1161\u11a8"]
    for token in range(151643,151669):
        a,b = struct.unpack_from("<II",offsets,4*token)
        prompts.append("x" + data[a:b].decode() + "😀")
    for prompt in prompts:
        body = prompt.encode()
        old,new = (subprocess.check_output([exe],input=body) for exe in (previous,helper))
        if len(body)>64 or not any(old) or old!=new:
            raise ValueError(f"byte tokenizer request mismatch on {prompt!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client","helper","previous_helper"):
        parser.add_argument(field,type=Path)
    args = parser.parse_args()
    check(args.client, CLIENT)
    check(args.helper, HELPER)
    compare_encoder(args.helper,args.previous_helper,padded=True,formatted=True)
    check_tokens(args.helper,args.previous_helper)
    print("both byte-view handoffs, bounded controls and all added-token records matched")
