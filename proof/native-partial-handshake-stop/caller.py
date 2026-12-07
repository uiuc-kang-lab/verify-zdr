"""Follow the selected client's Io return into connect_nitro and the CLI's error branch."""
import hashlib
import struct

from cursor_stage import require


def caller_path(image, state, expected_io=3):
    from first_flight_client import wire

    # A successfully constructed provider has a nonnull data word.
    has_drop, has_size = state
    s = wire.Wire(image, stack_bytes=0x1600, sp_offset=0x800)
    main_sp = s.sp
    outer_ret = main_sp + s.bv(0x2d0)
    s.start(0x38a8dc)
    s.until(0x389e68)
    wrapper_sp = s.word("sp")
    s.add("connect_nitro receives main result storage",s.word("x19"),outer_ret)
    s.add("connect_nitro frame",wrapper_sp,main_sp-s.bv(0x250))
    # Execute the wrapper from the native main call. Supply the permitted successful
    # results of the fallible provider constructor and scratch allocator at their ABI.
    data = s.place("live_provider_data",32,True)
    table = s.place("live_provider_vtable",24)
    drop_target = s.symbol("live_drop_target",0x1234000) if has_drop else s.bv(0)
    if has_drop: s.domain.append(s.a.distinct(drop_target,s.bv(0)))
    size = s.symbol("positive_layout_size",8) if has_size else s.bv(0)
    if has_size: s.domain.append(s.a.distinct(size,s.bv(0)))
    align = s.symbol("live_layout_alignment",8)
    s.words(table,drop_target,size,align)
    s.write(main_sp+s.bv(0xe8),s.arbitrary("policy",0xb0))
    s.until(0x513358)
    bundle=s.word("x8")
    s.add("provider bundle destination",bundle,wrapper_sp+s.bv(0xd8))
    s.ordinary("ordinary successful provider acquisition",0x389e84)
    s.words(bundle,data,table)
    s.write(bundle+s.bv(16),s.arbitrary("provider_state",32))
    s.until(0x38b0d4,0x389f34)
    s.add("successful provider arm",s.word("pc"),0x38b0d4)
    s.ordinary("ordinary allocation shim",0x389edc)
    s.until(0x38b0d0)
    s.args("allocate the input scratch",0x40b0,1)
    s.ordinary("ordinary successful scratch allocation",0x389ee8)
    scratch = s.place("request_scratch",0x40b0,True)
    s.put(x0=scratch)
    s.until(0x382a44,0x389fe8)
    s.add("ordinary selected effects callee",s.word("pc"),0x382a44)
    inner_ret = s.word("x8")
    s.add("ordinary effects result storage",inner_ret,wrapper_sp+s.bv(0xd8))
    s.add("preserved wrapper destination",s.word("x19"),outer_ret)
    s.add("client request scratch",s.word("x4"),scratch)
    # Instantiate the pinned kernel-zero/Started-cleanup return on this precise output slot.
    s.ordinary("proved effects::connect Io return",0x389f18)
    s.write(inner_ret,[3])
    s.write(inner_ret+s.bv(0x123),[2])
    s.until(0x38ed54,0x389f60)
    s.add("error adapter selected",s.word("pc"),0x38ed54)
    s.add("original Io argument",s.word("w0"),expected_io)
    s.ordinary("ordinary error conversion",0x389f2c)
    boxed=s.place("converted_error",8,True)
    s.put(x0=boxed)
    s.until(0x38b0c8)
    s.args("release original scratch",scratch,0x40b0,1)
    s.bytes_at("outer Err discriminant",outer_ret+s.bv(0x123),[2])
    s.add("outer error payload",s.a.concat(list(reversed(s.read(outer_ret,8)))),boxed)
    s.ordinary("ordinary scratch release",0x389fa0)
    if has_drop:
        s.until(0x389fb8)
        s.ins()
        s.add("selected live drop callback",s.word("pc"),drop_target)
        s.add("selected callback data",s.word("x0"),data)
        s.ordinary("ordinary vtable drop",0x389fbc)
    if has_size:
        s.until(0x38b0c8,0x38a8f0)
        s.add("selected owned layout release",s.word("pc"),0x38b0c8)
        s.args("same owned allocation",data,size,align)
        s.ordinary("ordinary layout release",0x389fd0)
    s.until(0x38a8f0)
    s.add("same main stack on return",s.word("sp"),main_sp)
    s.until(0x38ac2c,0x38a928)
    s.add("main chooses the error arm before request",s.word("pc"),0x38ac2c)
    s.add("main uses returned error payload",s.word("x22"),boxed)
    s.ordinary("ordinary error box allocation",0x38a908)
    error_box=s.place("error_box",8,True)
    s.put(x0=error_box)
    s.until(0x38a85c,0x38a928)
    s.add("enter main error cleanup",s.word("pc"),0x38a85c)
    return s.result()


def executable_bytes(image, pc, n):
    header=struct.unpack_from("<16sHHIQQQIHHHHHH",image)
    for i in range(header[10]):
        tag,flags,off,base,_,size,_,_=struct.unpack_from("<IIQQQQQQ",image,header[5]+i*header[9])
        if tag==1 and flags&1 and base<=pc and pc+n<=base+size:
            return image[off+pc-base:off+pc-base+n]
    raise ValueError("unmapped instruction range")


def cleanup_graph(image):
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    dis=Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    start,end=0x38a354,0x38ac2c
    text=executable_bytes(image,start,end-start)
    instructions={i.address:i for i in dis.disasm(text,start)}
    pending=[0x38a85c]
    reached=set()
    helpers=set()
    terminators=set()
    for example in [0x38aa98,0x38aaf0]:
        require(instructions[example].mnemonic=="bl","unidentified request or release site")
    while pending:
        pc=pending.pop()
        if pc in reached: continue
        require(pc in instructions and pc not in (0x38aa98,0x38aaf0),"request or release reachable from error cleanup")
        reached.add(pc)
        i=instructions[pc]
        op=i.mnemonic
        if op in ("b","bl") or op.startswith("b.") or op in ("cbz","cbnz","tbz","tbnz"):
            target=int(i.op_str.split("#")[-1],16)
            if op=="bl":
                helpers.add(target)
                if target==0x5426e8:
                    terminators.add(pc)
                    continue
                require(target in (0x5702b0,0x38b0c8,0x389490,0x3891e4,0x543034),
                        "unexpected main cleanup helper")
            else:
                pending.append(target)
                if op=="b": continue
        elif op=="ret":
            terminators.add(pc)
            continue
        else:
            require(op not in ("blr","br","svc","brk"),"unresolved transfer in main error cleanup")
        pending.append(pc+4)
    require(terminators=={0x38ac04,0x38ac28},"unexpected main error exits")
    require(instructions[0x38aa98].op_str=="#0x389ff4" and instructions[0x38aaf0].op_str=="#0x3890a8",
            "wrong original request or private output helper")
    fingerprint=b"".join(pc.to_bytes(8,"little")+instructions[pc].bytes for pc in sorted(reached))
    return {"entry":"0x38a85c","reachable_instructions":len(reached),
            "instructions_sha256":hashlib.sha256(fingerprint).hexdigest(),
            "return_or_exit_sites":list(map(hex,sorted(terminators))),"ordinary_helpers":list(map(hex,sorted(helpers))),
            "request_site":"0x38aa98","release_site":"0x38aaf0","reachable_request_or_release":False}
