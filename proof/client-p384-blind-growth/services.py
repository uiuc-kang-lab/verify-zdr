"""Selected successful allocator interfaces for movable BIGNUMs and linked pools."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-field-add"))
import native as arm
from machine import Slice, cell, region, setmem, touch

EXPAND = 0x3a6838
START, GET, END = 0x3a2e1c, 0x3a2fc4, 0x3a2f38


def check_expand(image, entries, top, owned, secure):
    """All capacities below the request, quantified live payloads and fresh backing."""
    machine = Slice(image, EXPAND)
    a = machine.a
    descriptor = region(machine, "number", 0x40050000, 24)
    stack = region(machine, "allocator_frame", 0x40051000, 64)
    fresh = machine.symbol("new_owned_storage", 0x40052000)
    old = machine.symbol("previous_owned_storage", 0x40053000) if owned else machine.bv(0)
    sp = stack + 64
    machine.domain.append((sp & 15) == 0)
    saved = arm.preserved(machine)
    live = machine.bv(top, 32)
    cap = machine.symbol("input_capacity", top, 32)
    need = machine.symbol("requested_words", top + 1, 32)
    flags = machine.symbol("owned_type_flags", 8 * int(secure) + 1, 32)
    sign = machine.symbol("input_sign", 0, 32)
    machine.domain.extend([a.bvule(live, cap), a.bvult(cap, need), a.bvule(need, machine.bv(12, 32)),
                           (flags & 2) == 0, (flags & 8) == (8 if secure else 0)])
    if not owned:
        machine.domain.append(cap == 0)
    lengths = [(fresh, a.zx(32, need)*8)]
    if owned:
        lengths.append((old, a.zx(32, cap)*8))
        machine.domain.extend([old != 0, old != fresh])
    machine.domain.append(fresh != 0)
    intervals = [(descriptor, descriptor+24), (stack, sp)]
    for base, length in lengths:
        end = base + length
        machine.domain.append(a.bvuge(end, base))
        for low, high in intervals:
            machine.domain.append(a.lor([a.bvule(end, low), a.bvule(high, base)]))
        intervals.append((base,end))
    fields = ((0, old), (8, live), (12, cap), (16, sign), (20, flags))
    for offset, value in fields:
        setmem(machine, descriptor + offset, value)
    values = [machine.symbol("live_limb_" + str(i), 23 + i) for i in range(top)]
    for i, value in enumerate(values):
        setmem(machine, old + 8 * i, value)
    lr = machine.symbol("outer_return", 0x71000000)
    arm.put(machine, "x0", descriptor)
    arm.put(machine, "x1", a.zx(32, need))
    arm.put(machine, "sp", sp)
    arm.put(machine, "x30", lr)
    calloc = "CRYPTO_secure_calloc" if secure else "CRYPTO_calloc"
    free = "CRYPTO_secure_clear_free" if secure else "CRYPTO_clear_free"
    reached = []
    for _ in range(90):
        pc = machine.word("pc").evaluate()
        if pc == lr.evaluate():
            break
        machine.add("executed allocator control point",machine.word("pc"),pc)
        if pc == entries[calloc]:
            arm.registers(machine, x0=a.zx(32, need), x1=8)
            arm.resume(machine, 0x3a659c if secure else 0x3a6590, fresh)
            reached.append("calloc")
        elif pc == entries["memcpy"]:
            arm.registers(machine, x0=fresh, x1=old, x2=8 * top)
            # Apply memcpy's contract to exactly the symbolic live words.
            for i in range(top):
                setmem(machine, fresh + 8*i, cell(machine, old + 8*i, 8))
            arm.resume(machine, 0x3a65c4, fresh)
            reached.append("copy")
        elif pc == entries[free]:
            arm.registers(machine, x0=old, x1=a.zx(32, cap)*8)
            arm.resume(machine, 0x3a65f8 if secure else 0x3a65ec, 0)
            reached.append("release")
        else:
            if not (EXPAND <= pc <= EXPAND + 16 or entries["bn_expand2"] <= pc <= 0x3a6610):
                raise ValueError("left the successful growth interface")
            ins = machine.step(pc, arm.REGS)
            touch(machine, ins)
            for access, _ in ins.getStoreAccess():
                write = access.getAddress()
                if not (stack.evaluate() <= write < sp.evaluate() or
                        (write, access.getSize()) in ((descriptor.evaluate(), 8), (descriptor.evaluate()+12, 4))):
                    raise ValueError("unexpected descriptor or payload write")
    else:
        raise ValueError("unsatisfied growth termination bound")
    if reached != ["calloc"] + (["copy"] if top else []) + (["release"] if owned else []):
        raise ValueError("unexpected successful allocation/copy/cleanup order")
    arm.registers(machine, pc=lr, x0=descriptor, sp=sp, **saved)
    for off, width, want in ((0, 8, fresh), (8, 4, live), (12, 4, need), (16, 4, sign), (20, 4, flags)):
        machine.add("installed fresh backing and preserved value metadata", cell(machine, descriptor+off, width), want)
    for i, value in enumerate(values):
        machine.add("preserved live integer word", cell(machine, fresh + 8*i, 8), value)
    machine.discharged()
    return len(machine.claims)


def pool(image, offset, schedule, moved=False):
    """Positive counts at every residue; preserve successful numeric backing changes across release and reborrow."""
    machine = Slice(image, START)
    a = machine.a
    context = region(machine, "context", 0x40010000, 72)
    current = region(machine, "current_pool_block", 0x40011000, 400)
    following = region(machine, "linked_next_pool_block", 0x40012000, 400) if offset in (0,15) else None
    slots = region(machine, "available_frame_slots", 0x40013000, 8)
    stack = region(machine, "call_stack", 0x40014000, 128)
    sp = stack + 128
    machine.domain.append((sp & 15) == 0)
    lr = machine.symbol("outer_return", 0x71000000)
    used = machine.symbol("entry_used", 16 + offset, 32)
    depth = machine.symbol("entry_frame_depth", 3, 32)
    frame_count = machine.symbol("frame_capacity", 32, 32)
    capacity = machine.symbol("pool_capacity", 48, 32)
    machine.domain.extend([used != 0, (used & 15) == offset, a.bvule(used, machine.bv(0xfffffffd, 32)),
                           a.bvuge(capacity, used + 2), depth != 0, a.bvule(depth, machine.bv(0x3ffffffd,32)),
                           a.bvuge(frame_count, depth + 2), a.bvugt(slots, a.zx(32, depth)*4)])
    indexes = slots - a.zx(32, depth)*4
    for off, value in ((8, current),(24, used),(28, capacity),(32, indexes),(40, depth),(44, frame_count),
                       (48, used),(52, machine.bv(0,32)),(56, machine.bv(0,32))):
        setmem(machine, context + off, value)
    if following is not None:
        setmem(machine, current + 392, following)
        setmem(machine, following + 384, current)
    def location(extra):
        index = (offset if offset else 16) + extra
        block = current if index < 16 else following
        return block, block + 24*(index % 16)
    records = []
    for i in range(2):
        _, obj = location(i)
        ptr = machine.symbol("retained_limb_pointer" + str(i), 0x45000000+i*4096)
        cap = machine.symbol("retained_limb_capacity" + str(i), 1, 32)
        flags = machine.symbol("retained_flags" + str(i), 1, 32)
        for off, val in ((0,ptr),(12,cap),(20,flags)):setmem(machine, obj+off, val)
        records.append((ptr, cap, flags))
    saved = arm.preserved(machine)
    live = 0
    marks = []
    allowed = [(stack.evaluate(),sp.evaluate()),(slots.evaluate(),slots.evaluate()+8)]
    allowed += [(context.evaluate()+off,context.evaluate()+off+n) for off,n in ((8,8),(24,4),(40,4),(48,4),(56,4))]
    for i in range(2):
        base = location(i)[1].evaluate()
        allowed += [(base+off,base+off+4) for off in (8,16,20)]
    original = machine.step
    def checked_step(pc, regs):
        ins = original(pc, regs)
        for address, _ in ins.getStoreAccess():
            low, length = address.getAddress(), address.getSize()
            if not any(lo <= low and low+length <= hi for lo,hi in allowed):
                raise ValueError("pool service wrote outside its owned fields")
        return ins
    machine.step = checked_step
    changed = False
    reborrowed = False
    for position, op in enumerate(schedule + ("SGE" if moved else "")):
        arm.put(machine,"pc",{"S":START,"G":GET,"E":END}[op])
        arm.put(machine,"x0",context);arm.put(machine,"sp",sp);arm.put(machine,"x30",lr)
        arm.until(machine,lr);arm.registers(machine,sp=sp,**saved)
        if op == "S":
            machine.add("frame saves previous used count",cell(machine,slots+4*len(marks),4),used+live)
            marks.append(live)
        elif op == "G":
            _, obj = location(live)
            ptr,cap,flags = records[live]
            arm.registers(machine,x0=obj)
            for off,n,want in ((0,8,ptr),(8,4,0),(12,4,cap),(16,4,0),(20,4,flags & 0xfffffffb)):
                machine.add("reserved correct logical scratch record",cell(machine,obj+off,n),want)
            if live == 0 and position >= len(schedule):
                reborrowed = True
            if moved and not changed and live == 0:
                # The numerical provider may install a new limb allocation.
                # Place its result in the borrowed number, then check the
                # real context services leave that descriptor with the pool.
                new = machine.symbol("postgrowth_owned_backing",0x46000000)
                newcap = machine.symbol("postgrowth_capacity",12,32)
                for off,value in ((0,new),(8,machine.symbol("postgrowth_top",10,32)),
                                  (12,newcap),(16,machine.symbol("postgrowth_sign",0,32))):
                    setmem(machine,obj+off,value)
                newflags = machine.symbol("postgrowth_flags",1,32)
                setmem(machine,obj+20,newflags)
                records[0] = (new,newcap,newflags)
                changed = True
            live += 1
        else:
            live = marks.pop()
        cursor = current if live == 0 else location(live-1)[0]
        for off,n,want in ((8,8,cursor),(24,4,used+live),(28,4,capacity),(32,8,indexes),
                           (40,4,depth+len(marks)),(44,4,frame_count),(48,4,used+live),(52,4,0),(56,4,0)):
            machine.add("pool frame/cursor accounting",cell(machine,context+off,n),want)
        for i,(ptr,cap,_) in enumerate(records):
            obj=location(i)[1]
            machine.add("preserved backing",cell(machine,obj,8),ptr)
            machine.add("preserved capacity",cell(machine,obj+12,4),cap)
    bodies = ((START,START+284),(GET,GET+776),(END,END+140),(0x3a76ec,0x3a76f8))
    if any(not any(lo <= pc < hi for lo,hi in bodies) for pc in machine.steps):
        raise ValueError("pool took an uncovered provider")
    if live or marks or (moved and not (changed and reborrowed)):
        raise ValueError("unbalanced scratch sequence or missing reborrow")
    machine.discharged()
    return len(machine.claims)


def verify(image, entries):
    grow_counts = []
    for secure in (False,True):
        for top in range(12):
            for owned in ((False,True) if top == 0 else (True,)):
                grow_counts.append(check_expand(image,entries,top,owned,secure))
    schedules = ("SGE","SGSEE","SGSGEE")
    claims = [pool(image,i,schedule,True) for schedule in schedules for i in range(16)]
    return {"positive_resize_cases": len(grow_counts), "resize_claims": sum(grow_counts),
            "positive_pool_classes": len(claims), "pool_claims": sum(claims),
            "pool_initial_used_residues": list(range(16)), "pool_schedules": list(schedules),
            "pool_reborrow_after_growth": True}


if __name__ == "__main__":
    import json
    print(json.dumps(verify(Path(sys.argv[1]).read_bytes(),json.load(sys.stdin))))
