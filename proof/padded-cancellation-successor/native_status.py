"""Check the successor service path from libc socket results to the stream step."""
import struct


def verify(snapshot, data, symbol, disassemble, sequence, loads, symbol_rows, registrations, client=False):
    def bytes_at(address, size):
        candidates = [segment[address-base:address-base+size] for base, (flags, segment, _) in loads(data)
                      if flags & 4 and base <= address and address+size <= base+len(segment)]
        if len(candidates) != 1:
            raise ValueError("expected one readable mapping")
        return candidates[0]

    def instructions(name):
        return disassemble(snapshot, *symbol(name))

    def branch(address):
        return f"#{address:#x}"

    convert = "<core::io::error::Error as core::convert::From<nix::errno::consts::Errno>>::from"
    mapping_pc = 0xb0f7a0
    table, got, page, kind_offset = ((0x62bd78, 0x62e000+1424, 0x311000, 0x8ec) if client
                                     else (0xbad038, 0xbb1000+2256, 0x203000, 0x398))
    slot = symbol("core::io::error::os_functions::OS_FUNCTIONS")[0]
    getter = "core::io::error::os_functions::get_os_functions"
    setter = "core::io::error::os_functions::set_functions::set_functions_inner"
    if struct.unpack("<Q",bytes_at(got,8))[0] != slot:
        raise ValueError("errno converter uses another registration slot")
    if client:
        for writing in (False, True):
            name = "<std::net::tcp::TcpStream as "+("core::io::write::Write>::write" if writing else "alloc::io::read::Read>::read")
            pc = symbol(name)[0]
            ops = instructions(name)
            spill = ("stp","x20, x19, [sp, #16]") if writing else ("str","x19, [sp, #16]")
            restore = ("ldp","x20, x19, [sp, #16]") if writing else ("ldr","x19, [sp, #16]")
            ret = [restore, ("ldp","x29, x30, [sp], #32"), ("ret","")]
            sequence(ops,0,("stp","x29, x30, [sp, #-32]!"),spill,("mov","x29, sp"),("ldr","w0, [x0]"),
                     ("mov","w3, #0x4000" if writing else "w3, wzr"),
                     ("bl",branch(0x5a1650 if writing else 0x5a0354)))
            if writing:
                sequence(ops,0x18,("mov","x19, x0"),("cmn","x0, #0x1"),("mov","x1, x0"),
                         ("b.eq",branch(pc+0x3c)),("cmn","x19, #0x1"),("cset","w0, eq"),*ret)
            else:
                sequence(ops,0x18,("cmn","x0, #0x1"),("b.eq",branch(pc+0x34)),("mov","x1, x0"),
                         ("mov","x0, xzr"),*ret)
            err = 0x3c if writing else 0x34
            saved = "x20" if writing else "x19"
            sequence(ops,err,("bl",branch(symbol("__errno_location")[0])),("adrp","x8, #0x62e000"),("nop",""),
                     ("adr","x9, "+branch(table)),("ldr","x8, [x8, #1424]"),("ldrsw", saved+", [x0]"),
                     ("ldr","x8, [x8]"),("cmp","x8, x9"),("b.ne",branch(pc+(0x7c if writing else 0x70))))
            if writing:
                sequence(ops,0x60,("mov","w8, #0x2"),("orr","x1, x8, x20, lsl #32"),
                         ("cmn","x19, #0x1"),("cset","w0, eq"),*ret)
                sequence(ops,0x7c,("nop",""),("adr","x0, "+branch(table)),("bl",branch(symbol(setter)[0])),
                         ("b",branch(pc+0x60)))
            else:
                tag = [("mov","w8, #0x2"),("mov","w0, #0x1"),("orr","x1, x8, x19, lsl #32"),*ret]
                sequence(ops,0x58,*tag)
                sequence(ops,0x70,("nop",""),("adr","x0, "+branch(table)),("bl",branch(symbol(setter)[0])),*tag)
    else:
        for method, operation, libc, flags in [
            ("alloc::io::read::Read>::read", "recv", 0xb8a8ec, "w3, wzr"),
            ("core::io::write::Write>::write", "send", 0xb8a934, "w3, #0x4000"),
        ]:
            adapter = "<vsock::VsockStream as "+method
            pc = symbol(adapter)[0]
            nix = symbol("nix::sys::socket::"+operation)[0]
            ops = instructions(adapter)
            sequence(ops, 0, ("sub","sp, sp, #0x20"), ("stp","x29, x30, [sp, #16]"), ("add","x29, sp, #0x10"))
            sequence(ops, 0xc, ("ldr","w0, [x0]"), ("mov","x8, sp"), ("mov",flags),
                     ("bl",branch(nix)), ("ldr","w8, [sp]"), ("cbz",f"w8, {branch(pc+0x40)}"),
                     ("ldr","w0, [sp, #4]"), ("bl",branch(symbol(convert)[0])), ("mov","x1, x0"),
                     ("mov","w0, #0x1"), ("ldp","x29, x30, [sp, #16]"), ("add","sp, sp, #0x20"), ("ret",""))
            sequence(ops, 0x40, ("ldr","x1, [sp, #8]"), ("mov","x0, xzr"),
                     ("ldp","x29, x30, [sp, #16]"), ("add","sp, sp, #0x20"), ("ret",""))
            ops = instructions("nix::sys::socket::"+operation)
            sequence(ops, 0, ("stp","x29, x30, [sp, #-32]!"), ("str","x19, [sp, #16]"), ("mov","x29, sp"))
            sequence(ops, 0xc, ("mov","x19, x8"), ("bl",branch(libc)), ("cmn","x0, #0x1"),
                     ("b.eq",branch(nix+0x30)), ("str","x0, [x19, #8]"), ("str","wzr, [x19]"),
                     ("ldr","x19, [sp, #16]"), ("ldp","x29, x30, [sp], #32"), ("ret",""),
                     ("bl",branch(symbol("__errno_location")[0])), ("ldr","w0, [x0]"),
                     ("bl",branch(mapping_pc)), ("mov","w8, #0x1"), ("stp","w8, w0, [x19]"),
                     ("ldr","x19, [sp, #16]"), ("ldp","x29, x30, [sp], #32"), ("ret",""))

        cv = instructions(convert)
        cvpc = symbol(convert)[0]
        sequence(cv,0,("adrp","x8, #0xbb1000"),("nop",""),("adr","x9, "+branch(table)),
                 ("ldr","x8, [x8, #2256]"),("ldr","x8, [x8]"),("cmp","x8, x9"),("b.ne",branch(cvpc+0x28)),
                 ("mov","w8, #0x2"),("orr","x0, x8, x0, lsl #32"),("ret",""))
        sequence(cv,0x28,("stp","x29, x30, [sp, #-32]!"),("str","x19, [sp, #16]"),("mov","x29, sp"),
                 ("nop",""),("adr","x8, "+branch(table)),("mov","x19, x0"),("mov","x0, x8"),
                 ("bl",branch(symbol(setter)[0])),("mov","x0, x19"),("ldr","x19, [sp, #16]"),
                 ("ldp","x29, x30, [sp], #32"),("mov","w8, #0x2"),("orr","x0, x8, x0, lsl #32"),("ret",""))
    sequence(instructions(setter),0,("nop",""),("adr","x8, "+branch(slot)),("str","x0, [x8]"),("ret",""))
    sequence(instructions(getter),0,("nop",""),("adr","x8, "+branch(slot)),("ldr","x0, [x8]"),("ret",""))
    initial_table = struct.unpack("<Q", bytes_at(slot, 8))[0]
    initial_decoder = struct.unpack("<Q", bytes_at(initial_table + 8, 8))[0]
    sequence(disassemble(snapshot, initial_decoder, 8), 0, ("mov","w0, #0x2b"), ("ret",""))
    decoder = struct.unpack("<Q",bytes_at(table+8,8))[0]
    # Multiple Rust codegen units register different OS-function tables. Verify
    # every linked Unix decoder, including the relaxed ADR literal sequence.
    decoder_name = "std::sys::io::error::unix::decode_error_kind"
    copies = [int(parts[0], 16) for row in symbol_rows
              if len(parts := row.split(maxsplit=3)) == 4 and parts[3] == decoder_name]
    if decoder not in copies:
        raise ValueError("registered errno decoder is missing from the linked Unix decoders")
    kinds = bytes_at(page+kind_offset, 122)
    for pc in copies:
        ops = disassemble(snapshot, pc, 36)
        sequence(ops, 0, ("sub","w8, w0, #0x1"), ("cmp","w8, #0x79"), ("b.hi",branch(pc+28)))
        load, address = ops[12], ops[16]
        if load == ("nop","") and address[0] == "adr" and address[1].startswith("x9, #0x"):
            table_pc = int(address[1].removeprefix("x9, #"), 16)
        elif load[0] == "adrp" and load[1].startswith("x9, #0x") and address[0] == "add" and address[1].startswith("x9, x9, #0x"):
            table_pc = int(load[1].removeprefix("x9, #"), 16) + int(address[1].removeprefix("x9, x9, #"), 16)
        else:
            raise ValueError("unexpected Unix decoder table addressing")
        sequence(ops, 20, ("ldrb","w0, [x9, w8, uxtw]"), ("ret",""), ("mov","w0, #0x2b"), ("ret",""))
        if bytes_at(table_pc, 122) != kinds:
            raise ValueError("linked Unix errno decoders disagree")
    if not client:
        sequence(disassemble(snapshot,mapping_pc,36),0,("sub","w8, w0, #0x1"),("cmp","w8, #0x84"),
                 ("b.hi",branch(mapping_pc+28)),("adrp","x9, #0x203000"),("add","x9, x9, #0x310"),
                 ("ldrb","w0, [x9, w8, uxtw]"),("ret",""),("mov","w0, wzr"),("ret",""))
    errno_map = range(1,123) if client else bytes_at(0x203310,133)
    interrupted = [errno for errno, mapped in enumerate(errno_map,1) if 1 <= mapped <= 122 and kinds[mapped-1]==35]
    if interrupted != [4]:
        raise ValueError("unexpected interrupted errno in the linked tables")

    step = "confined_nitro::protocol::io_step"
    pc = symbol(step)[0]
    s = instructions(step)
    sequence(s,0,("cmp","x0, #0x1"),("b.ne",branch(pc+0x40)),("sub","sp, sp, #0x40"),
             ("stp","x29, x30, [sp, #16]"),("str","x21, [sp, #32]"),("stp","x20, x19, [sp, #48]"),
             ("add","x29, sp, #0x10"))
    sequence(s,0x40,("mov","x0, xzr"),("ret",""))
    sequence(s,0x1c,("and","x20, x1, #0x3"),("cmp","x20, #0x1"),("b.gt",branch(pc+0x48)))
    sequence(s,0x48,("cmp","x20, #0x2"),("b.ne",branch(pc+0xd8)),("lsr","x19, x1, #32"),("mov","x21, x1"),
             ("bl",branch(symbol(getter)[0])),("ldr","x8, [x0, #8]"),("mov","w0, w19"),("blr","x8"),
             ("mov","x1, x21"),("and","w8, w0, #0xff"),("cmp","w8, #0x23"),("b.ne",branch(pc+0x8c)),
             ("b",branch(pc+0xe8)))
    for start, end, tag in [(0x8c,0xc0,2),(0xe8,0x11c,1)]:
        sequence(s,start,("sub","x8, x20, #0x2"),("cmp","x8, #0x2"),("b.lo",branch(pc+end)))
        sequence(s,end,("mov",f"w0, #{tag:#x}"),("ldp","x20, x19, [sp, #48]"),("ldr","x21, [sp, #32]"),
                 ("ldp","x29, x30, [sp, #16]"),("add","sp, sp, #0x40"),("ret",""))
    return {"start":"libc socket result", "success":"original count", "interrupted_errno":interrupted,
            "nix_table_entries":0 if client else len(errno_map),"kind_table_entries":len(kinds),"registered_decoder_pc":hex(decoder),
            "direct_registrations":registrations(snapshot, data, loads, symbol_rows, symbol(setter)[0], disassemble, bytes_at, copies, initial_table),
            "startup_default_decoder_pc":hex(initial_decoder), "startup_default_kind":43,
            "equivalent_linked_decoders":[hex(pc) for pc in copies]}
