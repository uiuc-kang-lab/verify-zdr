"""Regenerate the post-authentication Verus PC blocks from the pinned native replay."""
import argparse
from pathlib import Path

TABLE = Path(__file__).with_name("authenticated_entry_table.rs")


def segments(pcs, digits):
    width, head = (14,0xa7ec08) if digits>=17 else (11,0xa7ebd0)
    first=pcs.index(head)
    loop=pcs[first:first+width]
    stop=first+digits*width
    if pcs[first:stop]!=loop*digits or pcs.count(head)!=digits:
        raise ValueError("unexpected native decimal loop")
    return pcs[:first],loop,pcs[stop:]


def encode(blocks):
    text=["//! Native PC blocks from check_entry_schedule.py.", "use vstd::prelude::*;", "verus! {"]
    for name, pcs in sorted(blocks.items()):
        text.append(f"pub closed spec fn {name}()->Seq<u64> {{ seq![")
        for k in range(0,len(pcs),8):
            text.append("    "+", ".join(f"{pc:#x}u64" for pc in pcs[k:k+8])+",")
        text.append("] }")
    text.extend(["pub proof fn lengths()", "    ensures"])
    for name,pcs in sorted(blocks.items()):
        text.append(f"        {name}().len()=={len(pcs)},")
    return "\n".join(text+["{}", "}", ""])


def ordinary_reader(image,path,client_hash):
    from check_genuine_request_count import qualify,certificate
    from check_preloaded_read_count import program,trace,Image as Client
    caller,_=qualify(image)
    certificate(caller)
    prefix=caller[:35]
    if prefix[-1]!=0xa79388 or caller[35]!=0xa7938d:
        raise ValueError("different input call or return PC")
    client=Client(path,client_hash)
    code=program(client)
    cuts=[]
    for pending,fee in ((True,57),(False,117)):
        frames=[]
        trace(client,code,[(65,"Single",False)],pending=pending,frames=frames,caller_return=caller[35])
        if len(frames)!=fee or frames[0]!=(0xa77b30,0xa7938d):
            raise ValueError("different ordinary input acquisition")
        cuts.append([pc for pc,_ in frames])
    if cuts[1][:len(cuts[0])]!=cuts[0] or cuts[0][-1]!=0xdb4ec5:
        raise ValueError("submission is not the actual prefix up to syscall")
    return prefix,cuts


def check_join(entry,caller,reader,order):
    # Project a single client task's certified PCs in their original order.
    entry_pcs=[pc for pc in order if 0xa79e93<=pc<=0xa7a02d or 0xa7eaf0<=pc<0xa7ecb4
               or 0xa7ecc0<=pc<0xa7ed66]
    caller_pcs=[pc for pc in order if 0xa79270<=pc<0xa79a34]
    if entry_pcs!=entry or caller_pcs!=caller or order!=entry_pcs+caller_pcs+reader:
        raise ValueError("different native dispatch or read ordering")
    if entry[-1]!=0xa7a02d or caller[0]!=0xa79270:
        raise ValueError("different genuine call edge")


def check(path):
    from check_genuine_entry import Image, DIRECT_CLIENT, replay
    from hashlib import sha256
    image=Image(path)
    if sha256(image.data).hexdigest()!=DIRECT_CLIENT:
        raise ValueError("unexpected client image")
    caller,reader_cuts=ordinary_reader(image,path,DIRECT_CLIENT)
    blocks={}
    for digits in range(10,21):
        cutoff=10**(digits-1)+345678901
        for same in (False,True):
            # For ten digits, pick a cutoff sufficiently far from time zero.
            if digits==10:
                cutoff=3345678901
            now=cutoff-(1100000000 if same else 2200000000)
            entry=replay(image,now,cutoff)
            if (entry[7:9]!=[0xa79ed6,0xa79edc] or entry[-7:-5]!=[0xa7a011,0xa7a017]
                    or entry.count(0xa79ed6)!=1 or entry.count(0xa7a011)!=1):
                raise ValueError("different session-copy call positions or return sites")
            prefix,loop,tail=segments(entry,digits)
            for reader,subtotal in zip(reader_cuts,(92,152)):
                order=entry+caller+reader
                check_join(entry,caller,reader,order)
                if len(order)!=len(entry)+subtotal:
                    raise ValueError("different three-component subtotal")
            parser="large" if digits>=17 else "small"
            for name,part in ((f"prefix_{parser}",prefix),(f"loop_{parser}",loop),
                              (f"exit_{parser}",tail[:1]),("tail_same" if same else "tail_earlier",tail[1:])):
                if blocks.setdefault(name,part)!=part:
                    raise ValueError(f"different {name} sequence")
            if len(prefix)!=(82 if digits>=17 else 84) or len(tail)!=(60 if same else 57):
                raise ValueError("different branch extent")
    # Retain all per-component PCs and their costs while moving one caller
    # instruction before the dispatch call that enters the caller.
    changed=entry[:-1]+caller[:1]+entry[-1:]+caller[1:]+reader
    try:
        check_join(entry,caller,reader,changed)
    except ValueError:
        pass
    else:
        raise ValueError("accepted interleaved entry and caller")
    if TABLE.read_text()!=encode(blocks):
        raise ValueError("Verus entry table differs from the native schedule")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    check(cli.parse_args().client)
    print("verified all 22 public entry schedules")
