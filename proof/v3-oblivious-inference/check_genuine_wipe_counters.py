"""Verify the PC/architectural-counter progress coordinate for both ordinary client body wipes."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_cleanup import replay as interiors
from check_genuine_request_count import FRAME, arbitrary, certificate, qualify, require
from check_genuine_schedule import verify_table
from check_recipient_slot_count import Image, machine, substitute
from triton import EXCEPTION, Instruction

# reset, alignment NOP, seven body PCs, loop exit, architectural register,
# first zero-based exclusive index, first index including mask and record drop.
WIPES = (
    (0xa79693,0xa79695,(0xa796a0,0xa796a8,0xa796b0,0xa796b8,0xa796c0,0xa796c4,0xa796cb),
     0xa796cd,"rcx",879,1167),
    (0xa799e5,0xa799e7,(0xa799f0,0xa799f8,0xa79a00,0xa79a08,0xa79a10,0xa79a14,0xa79a1a),
     0xa79a1c,"rax",2841,3129),
)


def wipe(image, definition, exclusive, composed):
    reset,nop,pcs,exit_pc,register,first,joined = definition
    width = 1052
    repeats = width//4
    expected = list(pcs)*repeats
    for schedule,start in ((exclusive,first),(composed,joined)):
        require(schedule[start-2:start+len(expected)+1]==[reset,nop,*expected,exit_pc] and
                all(schedule.count(pc)==repeats for pc in pcs),"different native wipe window")

    m = machine(image,reset,exit_pc)
    m.setreg("rsp",FRAME)
    m.cpu.symbolizeRegister(getattr(m.r,register))
    body = FRAME+0x54c
    arbitrary(m,body,width)
    def execute(pc):
        m.setreg("rip",pc)
        ins = Instruction(pc,m.raw[pc:pc+15])
        require(m.cpu.processing(ins)==EXCEPTION.NO_FAULT,"unsupported native wipe instruction")
        return m.get("rip"),ins.getStoreAccess()

    pc, accesses = execute(reset)
    require(pc==nop and not accesses,"different wipe reset")
    pc, accesses = execute(nop)
    require(pc==pcs[0] and not accesses,"different loop entry")
    for iteration in range(repeats):
        for phase,site in enumerate(pcs):
            require(pc==site and m.get(register)==4*(iteration+int(phase>=5)),
                    "different PC or pre-instruction loop counter")
            pc, accesses = execute(site)
            if phase<4:
                address = body+4*iteration+phase
                require(len(accesses)==1,"absent or repeated wipe store")
                cell,value = accesses[0]
                require(cell.getSize()==1 and m.fixed(cell.getLeaAst())==address and m.fixed(value)==0,
                        "different byte address or value")
            else:
                require(not accesses,"unexpected write in loop control")
    require(pc==exit_pc and m.get(register)==width,"different wipe exit")
    return {"first_pc":hex(pcs[0]),"counter_register":register,
            "exclusive_first_and_last_head":[first,first+7*(repeats-1)],
            "composed_first_and_last_head":[joined,joined+7*(repeats-1)],
            "iterations":repeats,"exit_counter":width}


def check(path):
    image = Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different client ELF")
    exclusive,_ = qualify(image)
    certificate(exclusive)
    _,_,callees = interiors(path)
    composed = []
    for pc in exclusive:
        composed.append(pc)
        composed.extend(callees.get(pc,()))
    verify_table(composed)
    result = [wipe(image,w,exclusive,composed) for w in WIPES]
    for index,site,old,new,reason in [
        (0,0xa796c0,"4883c104","4883c108","loop counter"),
        (1,0xa799f0,"c684044c05000000","c684044d05000000","byte address"),
    ]:
        changed = substitute(image,site,bytes.fromhex(old),bytes.fromhex(new))
        try:
            wipe(changed,WIPES[index],exclusive,composed)
        except ValueError as exc:
            require(reason in str(exc),"unexpected mutation failure")
        else:
            raise ValueError("accepted a changed wipe counter or store")
    return result


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    print(json.dumps(check(parser.parse_args().client),indent=2))
