"""Discharge the two native word-reducer cuts with changed instead of retained backing."""
from contextlib import contextmanager
from pathlib import Path
import sys

from relocation import specialize
from routes import P
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"client-p384-mont-decode"))
import decode_paths as frozen
from decode_machine import OUT, SCR, MD, WD, OD, constant, ldwords, storewords

OLD=0x710000


@contextmanager
def provider(machine, ranges):
    original=machine.writable
    machine.writable=original+ranges
    try:
        yield
    finally:
        machine.writable=original


def retire(machine):
    original_load,original_store=machine.load,machine.store
    def load(address,width):
        if OLD <= address < OLD+96 or address < 256:
            raise ValueError("reducer read retired backing")
        return original_load(address,width)
    def store(address,value):
        if OLD <= address < OLD+96 or address < 256:
            raise ValueError("reducer wrote retired backing")
        return original_store(address,value)
    machine.load,machine.store=load,store


def setup_growth(machine,obj,top,cap,old_present,limbs):
    old=OLD if old_present else 0
    with provider(machine,[(obj,obj+24),(OLD,OLD+96)]):
        machine.store(obj,constant(old))
        machine.store(obj+8,constant(top,32))
        machine.store(obj+12,constant(cap,32))
        if top:
            if not old_present:raise ValueError("unbacked live integer")
            storewords(machine,OLD,limbs)


def finish_growth(machine,obj,top,words,where):
    if machine.load(obj+8,32)!=constant(top,32):
        raise ValueError("resize sees different live top")
    old=machine.addr(machine.load(obj,64))
    require_capacity=machine.addr(machine.load(obj+12,32))
    if not top<=require_capacity<words:raise ValueError("not a positive relocation")
    with provider(machine,[(obj,obj+24),(where,where+8*words)]):
        storewords(machine,where,ldwords(machine,old,top))
        machine.store(obj,constant(where))
        machine.store(obj+12,constant(words,32))
    retire(machine)


def checked(solver,code,pcs,litword):
    prefix=specialize(frozen.prologue,[
        ("top,litword,fail=False,wrong=False","top,litword,old_present,fail=False,wrong=False"),
        ("storewords(m,WD,vals)",
         "setup_growth(m,SCR,top,top,old_present,vals[:top]);storewords(m,WD,[m.fresh(f'fresh{i}') for i in range(12)])"),
        ("callee(m,constant(0 if fail else SCR))","finish_growth(m,SCR,top,12,WD);callee(m,constant(SCR))")
    ],{"setup_growth":setup_growth,"finish_growth":finish_growth})
    # The prefix establishes the relocated scratch as the source for the same
    # six native numerical rounds already verified by the predecessor.
    n_prefix=0
    for top in range(12):
        for present in ((False,True) if top==0 else (True,)):
            prefix(solver,code,pcs,P,top,litword,present)
            n_prefix+=1
    ending=specialize(frozen.tail,[
        ("borr,od,wrong=False,fail=False","borr,od,top,old_present,wrong=False,fail=False"),
        ("src=[m.fresh(f's{i}') for i in range(6)]",
         "setup_growth(m,OUT,top,top,old_present,[m.fresh(f'previous{i}') for i in range(top)])\n    src=[m.fresh(f's{i}') for i in range(6)]"),
        ("callee(m,constant(0 if fail else OUT))","finish_growth(m,OUT,top,6,od);callee(m,constant(OUT))")
    ],{"setup_growth":setup_growth,"finish_growth":finish_growth})
    n_tails=0
    for od in (OD,WD-0x1000):
        for carry,borrow in ((0,0),(0,1),(1,1)):
            for top in range(6):
                for present in ((False,True) if top==0 else (True,)):
                    ending(solver,code,pcs,P,carry,borrow,od,top,present)
                    n_tails+=1
    return {"moved_scratch_prefixes":n_prefix,"moved_output_tails":n_tails,"destination_orderings":2}
