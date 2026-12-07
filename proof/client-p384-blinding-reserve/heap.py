"""The selected musl allocator's existing ordinary size-class-three slot path."""
from execution import Run, STOP, require
from native import put,registers,cell

MALLOC=0x560b5c
ACTIVE=0x60ca98+(10+3)*8
COUNTER=0x60ca98+12
SIZE_TABLE=0x30a018
BIT_TABLE=0x30a078


def allocate48(image,i,old_header,zero_cycle):
    x=Run(image,MALLOC,80)
    s=x.s;a=s.a
    meta=x.object("active_class_three_metadata",0x51002000,40)
    group=x.object("accessible_group_through_selected_slot",0x51003000,16+64*(i+1))
    s.domain.append((group & 15)==0)
    slot=group+16+64*i
    length=s.symbol("highest_usable_index",max(1,i),16)
    s.domain.extend([a.bvuge(length,s.bv(max(1,i),16)),a.bvule(length,s.bv(31,16))])
    # Only the size class and last-slot fields are fixed. A non-singleton
    # group takes the ordinary class stride irrespective of higher metadata.
    bits=s.symbol("ordinary_group_freeable_bit",1,16)&s.bv(1,16)
    higher=s.symbol("high_group_mapping_bits",0x9000,16)&s.bv(0xf000,16)
    packed=length|(bits<<5)|s.bv(3<<6,16)|higher
    mask=s.symbol("available_slot_mask",1<<i,32)
    s.domain.append((mask&s.bv((1<<(i+1))-1,32))==s.bv(1<<i,32))
    x.init(meta+16,group);x.init(meta+24,mask);x.init(meta+32,packed)
    x.global_at(0x609373,1,s.bv(0,8));x.global_at(0x6093f8,4,s.bv(0,32))
    x.global_at(ACTIVE,8,meta)
    counter=s.symbol("allocation_rotation_counter",0 if zero_cycle else 61,32)
    x.global_at(COUNTER,4,counter)
    # Original loaded size-class and trailing-zero tables.
    index=((1<<i)*0x076be629 & 0xffffffff)>>27
    for addr,n,val in ((BIT_TABLE+index,1,i),(SIZE_TABLE+6,2,4)):
        require(int.from_bytes(s.static(addr,n,4),"little")==val,"original size-class/bit table")
        x.global_at(addr,n,s.bv(val,n*8))
    header=s.symbol("old_header_marker",0x83 if old_header else 0,8)
    offset=s.symbol("old_offset",255 if zero_cycle else 5,16)
    s.domain.append(header!=0 if old_header else header==0)
    residue=(a.extract(7,0,offset)+s.bv(1,8)) if old_header else a.extract(7,0,counter)
    s.domain.append(residue==0 if zero_cycle else residue!=0)
    x.init(slot-3,header);x.init(slot-2,offset);x.init(slot-4,s.bv(0,8))
    put(s,"x0",48)
    writes=[]
    old_step=s.step
    def checked(pc,regs):
        ins=old_step(pc,regs)
        for mem,_ in ins.getStoreAccess():
            addr=mem.getAddress()
            if not x.stack.evaluate()<=addr<x.sp.evaluate():
                writes.append((addr,mem.getSize()))
        return ins
    s.step=checked
    for _ in range(160):
        pc=s.word("pc").evaluate()
        if pc==STOP:break
        x.step(pc)
    registers(s,pc=x.lr,x0=slot,sp=x.sp,**x.saved)
    s.add("consume just the first available slot",cell(s,meta+24,4),mask-s.bv(1<<i,32))
    require(writes==[(meta.evaluate()+24,4),(slot.evaluate()-3,1),(slot.evaluate()-2,2),
                     (slot.evaluate()+48,1),(slot.evaluate()+55,1),(slot.evaluate()+56,4),
                     (slot.evaluate()-3,1)],"slot write footprint")
    s.add("selected slot header",cell(s,slot-3,1),0xa0+i)
    s.add("aligned group-relative offset",cell(s,slot-2,2),4*i)
    s.add("payload end marker",cell(s,slot+48),0)
    s.add("reserved suffix byte count",cell(s,slot+56,4),12)
    s.discharged()
    return len(s.steps),len(s.claims)


def copy_occupied_limbs(image,top):
    # A growing six-word coordinate has at most five live words. Zero top
    # skips memcpy at the expansion site. For every other top, execute the
    # actual linked small copy on disjoint current and replacement storage.
    size=top*8
    x=Run(image,0x56c2f0,16)
    s=x.s
    src=x.object("old_occupied_limbs",0x51002000,size,False)
    dst=x.object("replacement",0x51003000,48)
    data=[s.symbol(f"old_word_{i}",i+19) for i in range(top)]
    for i,b in enumerate(data):x.init(src+8*i,b)
    for i in range(6):x.init(dst+8*i,s.bv(0))
    for n,v in dict(x0=dst,x1=src,x2=size).items():put(s,n,v)
    for _ in range(40):
        pc=s.word("pc").evaluate()
        if pc==STOP:break
        x.step(pc)
    registers(s,pc=x.lr,sp=x.sp,x0=dst,**x.saved)
    for i in range(6):s.add("copied occupied limbs and preserved zero suffix",cell(s,dst+8*i,8),data[i] if i<top else 0)
    s.discharged()
    return len(s.steps),len(s.claims)
