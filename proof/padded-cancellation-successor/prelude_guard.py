"""Check authentication and session-result gates before the CLI's private prompt read."""
import re


def verify(snapshot, data, symbol, disassemble, sequence, function_graph):
    def at(pc):
        return f"#{pc:#x}"
    def require(value, reason):
        if not value:
            raise ValueError(reason)
    def graph(fn, final=None):
        g, reachable = function_graph(data, fn, final)
        ops = disassemble(snapshot, *fn)
        terminal = {at(symbol(name, exact=True)[0]) for name in
                    ("alloc::alloc::handle_alloc_error", "alloc::raw_vec::handle_error", "std::process::exit")}
        for off, (op, addr) in ops.items():
            if op == "bl" and addr in terminal:
                g[off] = []
        return g, reachable, ops
    def required_edge(g, start, dest, source, successor):
        require(successor in g[source] and dest in reach(g, start), "missing reachable gate")
        cut = {**g, source:[n for n in g[source] if n != successor]}
        require(dest not in reach(cut, start), f"gate bypass at {source:#x} to {dest:#x}")
    def single_entry(g, first, last):
        for node in range(first+4, last+1, 4):
            require([k for k, edges in g.items() if node in edges] == [node-4],
                    f"alternate entry into result check at {node:#x}")
    conn = symbol("confined_nitro::protocol::connect_nitro::<", "TcpStream")
    pc = conn[0]
    g, reach, ops = graph(conn)
    ok = 0x3a0ddc-pc
    checks = [
        (0x3a0a0c, symbol("<confined_boundary::nitro_client::Attested<", ">::verify_evidence")[0],
         [("ldr","x8, [sp, #3200]"), ("cmn","x8, #0x1"), ("b.eq",at(pc+0x1b8))], 0x3a0a1c),
        (0x3a0a94, symbol("confined_boundary::policy::check",exact=True)[0],
         [("mov","w8, #0xff"), ("bics","wzr, w8, w0"), ("b.ne",at(pc+0x628))], 0x3a0aa4),
        (0x3a0ab4, symbol("<confined_tee::channel::NoiseInitiator as ", ">::build_initiator")[0],
         [("ldrb","w8, [sp, #3608]"), ("cmp","w8, #0x2"), ("b.eq",at(pc+0x628))], 0x3a0ac4),
        (0x3a0ae0, symbol("confined_boundary::handshake::initiate::<")[0],
         [("ldrb","w8, [sp, #3608]"), ("cmp","w8, #0x2"), ("b.ne",at(pc+0x6d4))], 0x3a0b9c),
    ]
    for call, target, guard, successor in checks:
        off = call-pc
        sequence(ops, off, ("bl",at(target)), *guard)
        end = off+4*len(guard)
        single_entry(g, off, end)
        required_edge(g, 0, ok, end, successor-pc)
    finish = 0x3a0d14-pc
    sequence(ops, finish, ("bl",at(symbol("confined_boundary::handshake::finish_client::<")[0])),
             ("ldrb","w27, [sp, #2387]"), ("cmp","w27, #0x2"), ("b.ne",at(pc+0x8a0)))
    single_entry(g, finish, finish+12)
    # The first branch on the finish tag reunites before the final tag test.
    # The final compare uses the original W27 across deallocations and memcpy.
    required_edge(g, 0, ok, finish, finish+4)
    sequence(ops, 0x8e4, ("cmp","w27, #0x2"), ("b.eq",at(pc+0x1b8)))
    required_edge(g, 0, ok, 0x8e8, 0x8ec)
    sequence(ops, ok, ("strb","w27, [x19, #291]"))
    errors = [0x3a0698-pc, 0x3a0b2c-pc]
    for store in errors:
        sequence(ops, store-8, ("mov","w8, #0x2"), ("str","x0, [x19]"), ("strb","w8, [x19, #291]"))
        single_entry(g, store-8, store)
    # Check the ABI result pointer and the finish discriminant along all
    # paths to their uses. Called routines must preserve X19 and X27.
    stores = {ok, *errors}
    result_paths = {n for n in reach(g, 0) if stores.intersection(reach(g, n))}
    mentions = {n:ops[n] for n in result_paths if re.search(r"\b[wx]19\b", ops[n][1])}
    expected = {0x14:("stp","x20, x19, [sp, #80]"), 0x2c:("mov","x19, x8"),
                ok-20:("add","x0, x19, #0x1"), ok-8:("strb","w8, [x19]"), ok:("strb","w27, [x19, #291]")}
    for store in errors:
        expected[store-4] = ("str","x0, [x19]")
        expected[store] = ("strb","w8, [x19, #291]")
    require(mentions == expected, "session result pointer has another use")
    for store in stores:
        required_edge(g, 0, store, 0x2c, 0x30)
    finish_paths = {n for n in reach(g, finish+4) if ok in reach(g, n)}
    tag_uses = {n:ops[n] for n in finish_paths if re.search(r"\b[wx]27\b", ops[n][1])}
    require(tag_uses == {finish+4:("ldrb","w27, [sp, #2387]"), finish+8:("cmp","w27, #0x2"),
                         0x8e4:("cmp","w27, #0x2"), ok:("strb","w27, [x19, #291]")},
            "finish tag changed before publication")
    returns = {n for n, ins in ops.items() if ins == ("ret","")}
    cut = {**g, **{n:[] for n in [ok]+errors}}
    require(returns and not returns.intersection(reach(cut, 0)), "return lacks session discriminant")
    main = symbol("nitro_client::main", exact=True)
    base = main[0]
    g, reach, ops = graph(main, symbol("std::process::exit", exact=True)[0])
    def unique(name):
        [off] = [n for n, op in ops.items() if op == ("bl", at(symbol(name, exact=True)[0]))]
        return off
    reader = unique("nitro_client::read_prompt::<std::fs::File>")
    stdin = unique("std::io::stdio::stdin")
    call = 0x39a898-base
    sequence(ops, call-20, ("add","x8, sp, #0x2d0"), ("add","x0, sp, #0x19c"), ("add","x1, sp, #0xe8"),
             ("mov","w2, #0x1"), ("add","x25, sp, #0x2d0"), ("bl",at(pc)),
             ("ldrb","w24, [sp, #1011]"), ("ldr","x22, [sp, #720]"), ("cmp","w24, #0x2"),
             ("b.ne",at(base+0x878)))
    single_entry(g, call-20, call+16)
    for dest in (stdin, reader):
        required_edge(g, 0, dest, call+16, 0x878)
    sequence(ops, stdin, ("bl", at(symbol("std::io::stdio::stdin",exact=True)[0])),
             ("sub","x8, x29, #0x30"), ("sub","x0, x29, #0x48"), ("stur","wzr, [x29, #-72]"),
             ("bl",at(symbol("<std::os::fd::owned::BorrowedFd>::try_clone_to_owned",exact=True)[0])),
             ("ldur","w8, [x29, #-48]"), ("cbz","w8, "+at(base+0x904)))
    single_entry(g, stdin, stdin+24)
    required_edge(g, 0, reader, stdin+24, 0x904)
    # Reversing the sense of the caller's tag check would expose the prompt
    # read to a failed connection. Check reachability from both branch arms.
    require(reader not in reach(g, call+20) and reader in reach(g, 0x878), "failure-arm control")
    return {"connect_pc":hex(pc), "success_store_pc":hex(pc+ok), "prerequisite_calls":[hex(x[0]) for x in checks]+[hex(pc+finish)],
            "stdin_pc":hex(base+stdin), "prompt_read_call_pc":hex(base+reader), "rejected_tag":2}
