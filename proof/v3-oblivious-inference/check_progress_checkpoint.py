"""Check ordinary preparation precedes checkpoint launch in each ordered client role."""
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_timed_poll import dominates
from check_wipe import block


def check(image, *, contiguous_receipt=False, stack_latch=False):
    for role, prep, checkpoint, guard, reg, sites in (
        ("13cover_request", 0x2e7, 0x555, 0x413, "r12", ((0x8e,0x91,0x97),(0x160,0x163,0x169),(0x29c,0x2a9,0x2af))),
        ("15genuine_request", 0x230, 0x454, 0x2fa, "r14", ((0x16d,0x170,0x176),)),
    ):
        checkpoint_marker = "checkpoint7request"
        if contiguous_receipt and role == "13cover_request":
            prep, checkpoint, reg = 0x2da, 0x86b, "r13"
            checkpoint_marker = "17client_checkpoint3run"
            sites = ((0x88,0x8b,0x91),(0x157,0x15a,0x160),(0x28c,0x29c,0x2a2))
        if stack_latch:
            if role == "13cover_request":
                checkpoint,reg = 0x55d,"r13"
                sites = ((0x8e,0x91,0x97),(0x165,0x168,0x16e),(0x29c,0x2a9,0x2af))
            else:
                prep,checkpoint,sites = 0x240,0x45f,((0x17d,0x180,0x186),)
        body = instructions(image.path,role,"t")
        base = min(body)
        def callee(pc):
            nxt, asm = body[pc]
            assert asm.startswith("call ")
            dest = indirect_target(image,(nxt,asm)) if "*" in asm else int(asm.split()[1],16)
            return image.names.get(dest,"")
        assert callee(base+prep).endswith("9v3_prompt19prepare_padded_read")
        assert checkpoint_marker in callee(base+checkpoint)
        noreturn = {pc for pc,(_,asm) in body.items() if asm.startswith("call ") and "18handle_alloc_error" in callee(pc)}
        assert noreturn
        targets = {int(asm.split()[1],16) for _,asm in body.values() if asm.startswith("j")}
        stores = set()
        for test, jump, store in sites:
            test, jump, store = base+test, base+jump, base+store
            block(body,test,"test %rax,%rax")
            pc = body[test][0]
            while pc < jump:
                pc, ins = body[pc]
                assert ins.split()[0] in ("lea","mov") and not ins.endswith(",%rax")
            assert not any(test < pc <= jump for pc in targets)
            assert pc == jump and body[jump][1].startswith("je ")
            assert body[jump][0] == store
            dominates(body,store,(jump,store),noreturn=noreturn)
            block(body,store,f"mov %rax,%{reg}")
            stores.add(store)
        block(body,base+guard,f"test %{reg},%{reg}")
        branch = body[base+guard][0]
        assert branch not in targets and body[branch][1].startswith("je ")
        # Remove the preparation-return edge. On the remaining paths track
        # only a proved non-null error pointer in the ABI-preserved register.
        pending = [(base,False)]
        visited = set()
        while pending:
            pc,nonnull = pending.pop()
            if (pc,nonnull) in visited:
                continue
            visited.add((pc,nonnull))
            assert pc != base+checkpoint, "checkpoint reachable before preparation returned"
            nxt, asm = body[pc]
            op, _, args = asm.partition(" ")
            if pc == base+prep or pc in noreturn or op in ("ret","int3","ud2"):
                continue
            if pc == branch and nonnull:
                pending.append((nxt, True))
                continue
            if op.startswith("j"):
                target = int(args,16)
                pending.append((target,nonnull))
                if op == "jmp":
                    continue
            elif pc in stores:
                nonnull = True
            elif op != "call" and op not in ("test","cmp","push","nop","nopl","nopw"):
                # Forget the fact on any use of any width of this register.
                # This also covers implicit second destinations in xchg.
                if "%"+reg in args:
                    nonnull = False
            pending.append((nxt,nonnull))
        assert (branch,True) in visited and (base+prep,False) in visited
