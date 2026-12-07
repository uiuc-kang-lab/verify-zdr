"""Observe the real batch registers, subsequent scratch identities and point growth."""
import hashlib
import importlib.util
import subprocess

from execution import require
from import_replay import trace_rows


def trace(args,runner,path,cpu,wire):
    gcopy,batch,b0,b1,rev,sqr,batchret=0x3c97f8,0x3d4800,0x3d486c,0x3d4878,0x3d49f0,0x3d4bc8,0x3c9884
    be,bl0,bl1,fields,finish=0x3d4da8,0x3d4dd8,0x3d4de4,0x3d4e1c,0x3d4ef0
    field_calls=(0x3d4e38,0x3d4e5c,0x3d4e7c,0x3d4ea0,0x3d4ec4,0x3d4ee8)
    end_square=0x3d4bcc
    getret=0x3a32c8
    grow=0x3a6540
    sites={gcopy,batch,b0,b1,rev,sqr,end_square,batchret,be,bl0,bl1,fields,finish,getret,grow,
           0x560b5c,0x562070,0x5620f4,0x562298,0x562140,0x562144,0x5622dc,0x56231c,0x562384,0x56d2e8,0x5623e4,*field_calls}
    result=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                           ",".join(f"{pc:#x}+4" for pc in sorted(sites)),"-D",path,runner],
                          input=wire,capture_output=True,timeout=180)
    require((result.returncode,result.stderr,result.stdout)==(1,b"",b""),"archive signature verdict")
    phase="setup"; copied=[]; batch_objects=[]; gathered=[]; square=False; recovered=False
    calls=[]; growth=[]; destination=None; mallocs=[]; allocation=None
    for pc,r in trace_rows(path):
        if pc==gcopy:
            require(phase=="setup","unexpected later table write")
            copied.append(r[0])
        elif pc==batch:
            require(phase=="setup" and len(copied)==2 and r[1]>=2,"original two table copies")
            phase="batch";generator=copied[1];ctx=r[3]
        elif pc==b0 or pc==b1:
            require(phase=="batch","unexpected batch scratch acquisition")
            batch_objects.append(r[0])
        elif pc==rev and phase=="batch":
            require((r[1],r[3],r[4])==(batch_objects[1],batch_objects[0],ctx),"reverse operands")
        elif pc==sqr and phase=="batch" and r[26]==generator:
            require(not square and not recovered and r[1]==batch_objects[0] and r[3]==ctx,"generator square")
            square=True
        elif pc==getret and square:
            require(r[0]!=0,"generator square scratch acquisition")
            gathered.append(r[0])
        elif pc==end_square and square:
            require(r[0]==1 and len(set(gathered))==2 and len(gathered)==2,"actual compulsory two additional borrows")
            square=False;recovered=True
        elif pc==batchret:
            require(phase=="batch" and recovered and r[0]==1,"completed same batch normalization")
            phase="gap"
        elif pc==be:
            require(phase=="gap" and r[2]==ctx,"same context at blinder")
            phase="blind"
        elif pc in (bl0,bl1):
            require(phase=="blind" and r[0]==batch_objects[(bl0,bl1).index(pc)],"same physical borrowed number")
        elif pc==fields:
            require(phase=="blind","single nonzero draw")
            phase="fields"
        elif pc in field_calls:
            require(phase=="fields" and pc==field_calls[len(calls)],"six original field call sites")
            calls.append(pc);destination=r[1]
        elif pc==getret and phase=="fields":
            require(r[0] in gathered,"additional field scratch outside warmed records")
        elif pc==grow and phase=="fields":
            require(calls[-1] in (field_calls[1],field_calls[3],field_calls[5]) and r[0]==destination
                    and r[1]==6 and destination not in growth,"distinct point coordinate growing to six words")
            growth.append(destination)
        elif pc==0x560b5c and phase=="fields":
            require(allocation is None and r[0]==48 and len(growth)==len(mallocs)+1,"ordinary 48-byte raw request")
            allocation="select"; facts=[]; choice=None
        elif pc==0x562070 and allocation:
            require(r[0]==0,"archived single-thread allocator state");facts.append("single")
        elif pc==0x5620f4 and allocation=="select":
            allocation="existing" if r[1] else "select"
            if r[1]: choice=(r[1]&-r[1]).bit_length()-1
        elif pc==0x562298 and allocation=="select":allocation="slot search"
        elif pc==0x56d2e8 and allocation:
            require(r[0]==0,"ordinary inactive allocator lock"); facts.append("unlock")
        elif pc==0x562140 and allocation:
            require(allocation in ("existing","slot search"),"allocation route")
        elif pc==0x562144 and allocation=="existing":
            require(r[21]==choice and 0<=choice<=r[0]%32 and r[0]%32>=1,"live ordinary group and selected slot")
            facts.append("slot")
        elif pc==0x5622dc and allocation=="existing":
            require(r[1]==3 and r[4]==4,"native selected size class");facts.append("class")
        elif pc==0x56231c and allocation=="existing":
            require(r[4]==0,"original slot suffix sentinel");facts.append("sentinel")
        elif pc==0x562384 and allocation=="existing":
            returned=r[2]+64*choice
            require(r[0]==returned,"actual group slot beginning");facts.append("address")
        elif pc==0x5623e4 and allocation:
            require(r[0]!=0 and r[0]%16==0,"successful aligned returned raw capacity")
            if allocation=="existing":
                require(facts==["single","unlock","slot","class","sentinel","address"] and r[0]==returned,"missing native heap condition")
            mallocs.append(allocation);allocation=None
        elif pc==finish:
            require(phase=="fields" and tuple(calls)==field_calls and len(growth)==len(mallocs)<=3,"success reaches final flag store")
            phase="complete"
    require(phase=="complete" and not allocation,"archive callback incomplete")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),same_reborrowed_slots=True,
                completed_field_calls=len(calls),coordinate_growths=len(growth),ordinary_allocation_routes=mallocs)


def archive(args,root,work,client):
    from dispatch import selected,integration
    from check_primitive_vectors import build_linked_runner
    data,names,_=selected(args.elf)
    symbols,_=integration.native.elf.machine.symbols(data)
    def entry(name):
        [r]=[s for s in symbols if s['symbol']==name]
        pc,n=r['address'],r['size']
        return dict(symbol=name,pc=hex(pc),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(data,pc,n,5)).hexdigest(),
                    aliases=[s['symbol'] for s in symbols if s['address']==pc and s['symbol']!=name])
    vec=importlib.util.spec_from_file_location("archive_signatures",root/"proof/client-p384/vectors.py")
    vectors=importlib.util.module_from_spec(vec);vec.loader.exec_module(vectors)
    signed=work/"archive";signed.mkdir()
    runner=build_linked_runner(args.elf,signed,args.clang,args.lld,{"libc_start":entry("__libc_start_main"),
                    "verify_sig":entry(names["nitro"])},(root/"proof/client-p384/fixture.S").read_text(),client)
    output={}
    for cpu in ("cortex-a53","max"):
        output[cpu]=[trace(args,runner,signed/"original.trace",cpu,key+dg+sig) for key,dg,sig in vectors.historical_signatures()]
    return output
