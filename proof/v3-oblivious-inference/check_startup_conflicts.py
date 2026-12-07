"""Compute the conflict-free prefix frontier for the two post-birth continuations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_checkpoint_spawn_entry import AfterRelease
from check_child_start import Child
from check_complete_auth_entry import execute, enrolled_elf, extract
from check_dispatcher_parent import dispatcher
from check_entry_environment import TLS
from check_genuine_entry import DIRECT_CLIENT, Image, require
from startup_ownership import TABLE, render
from check_worker_clone import BASE, PAGE, STACK_SIZE, run_pthread

CHILD_TLS=BASE+PAGE+STACK_SIZE-0x940
ARENA=(0x70000000,0x78000000)


class SameParent(Child):
    """Initialize both branch projections with Child.prepare before authenticated entry."""
    def extend(self,m,image,readable,writable):
        AfterRelease.extend(self,m,image,readable,writable)
        before,events=run_pthread(m,image,readable,writable,False)
        require(events==[13,14,9,10,14,435],"different worker birth")
        tail,kernel=dispatcher(m,image,readable,writable)
        return before[1002:],tail,kernel


def kernel_rows(image,child,events,rseq):
    indexes=[i for i,row in enumerate(child) if image.load(row[0],2,5)==bytes.fromhex("0f05")]
    require(len(indexes)==len(events),"missing child syscall")
    rows={}
    for i,nr in zip(indexes,events):
        reads,writes=[],[]
        if nr==334:
            require(rseq,"unexpected rseq registration")
            # Includes all 32 bytes, not just the modeled CPU-ID store.
            reads.append((CHILD_TLS-256,32))
            writes.append((CHILD_TLS-256,32))
        elif nr==273:
            # Registration stores the pointer in kernel state. Conservatively
            # reserve the entire user robust-list head as a read here.
            reads.append((CHILD_TLS+0x2e0,24))
        elif nr==14:
            reads.append((CHILD_TLS+0x8f0,8))
        else:
            require(nr in (9,10,11,186),f"unclassified child syscall {nr}")
        rows[i]=(reads,writes)
    return rows


def merge(rows,extra):
    return [(pc,list(r)+list(extra.get(i,([],[]))[0]),list(w)+list(extra.get(i,([],[]))[1]))
            for i,(pc,r,w) in enumerate(rows)]


def first_access(rows):
    indices=({}, {})
    for i,(_,reads,writes) in enumerate(rows):
        for accesses,table in zip((reads,writes),indices):
            for addr,width in accesses:
                for byte in range(addr,addr+width):
                    table.setdefault(byte,i)
    return indices


def frontier(parent,child):
    """Return Pareto-minimal (parent index, child index) potential memory dependencies."""
    pr,pw=first_access(parent)
    cr,cw=first_access(child)
    collisions={}
    for a,b in ((pr,cw),(pw,cr),(pw,cw)):
        for addr in a.keys() & b.keys():
            collisions.setdefault((a[addr],b[addr]),set()).add(addr)
    result=[]
    last=len(child)
    for (pi,ci),addrs in sorted(collisions.items()):
        if ci<last:
            result.append((pi,ci,min(addrs)))
            last=ci
    return result


def disjoint_region(rows,lo,hi):
    return all(addr+n<=lo or hi<=addr for _,reads,writes in rows for addr,n in list(reads)+list(writes))


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    data={}
    # Asynchronous rseq CPU updates remain exclusively within the registered
    # thread's private TLS area. Reserve both locations for the ownership proof.
    owned_p=set(range(TLS-256,TLS-224))
    owned_c=set(range(CHILD_TLS-256,CHILD_TLS-224))
    reads_p=set()
    reads_c=set()
    for enabled in (False,True):
        ref=None
        for admit in (False,True):
            _,_,(initial,parent,syscalls)=execute(image,vdso,0,False,continuation=SameParent(vdso,admit,enabled))
            _,_,(child,events)=execute(image,vdso,0,False,continuation=Child(vdso,admit,enabled))
            parents={i:(r,w) for p,r,w in syscalls for i,(pc,_,_) in enumerate(parent) if pc==p}
            require(len(parents)==len(syscalls)==2,"missing parent syscall")
            p=merge(parent,parents)
            ch=merge(child,kernel_rows(image,child,events,enabled))
            require(disjoint_region(initial+p,*ARENA),"parent touches child arena VMA")
            require(disjoint_region(initial+p,CHILD_TLS-256,CHILD_TLS-224),"parent touches child rseq")
            require(disjoint_region(ch,TLS-256,TLS-224),"child touches parent rseq")
            require(not frontier(initial,ch),"child conflicts with initial parent return")
            require(disjoint_region(p,BASE,BASE+PAGE+STACK_SIZE),"parent touches initial child stack")
            pr,pw=first_access(p)
            cr,cw=first_access(ch)
            owned_p.update(pw)
            owned_c.update(cw)
            reads_p.update(pr)
            reads_c.update(cr)
            overlaps=frontier(p,ch)
            require(not overlaps,f"parent and child have a cross-thread memory conflict: {overlaps}")
            # A one-byte overlap at the very end of a widened child store must
            # be detected. Use an actual operand of the parent's mask syscall.
            mask=syscalls[0][1][0][0]
            perturbed=list(ch)
            pc,reads,writes=perturbed[-1]
            perturbed[-1]=(pc,reads,writes+[(mask-3,4)])
            require(bool(frontier(p,perturbed)),"missed overlapping child write to parent syscall input")
            # Also test the reverse direction using a kernel-written parent byte.
            target=syscalls[-1][2][0][0]
            perturbed[-1]=(pc,reads+[(target+7,1)],writes)
            require(bool(frontier(p,perturbed)),"missed child read of parent kernel output")
            record={"conflict_frontier":overlaps,"parent":len(p),"child":len(ch),"shared_read_bytes":len(pr.keys()&cr.keys()),
                    "parent_read_bytes":len(pr),"parent_written_bytes":len(pw),
                    "child_read_bytes":len(cr),"child_written_bytes":len(cw)}
            require(ref is None or ref==record,"private startup footprints")
            ref=record
        data["registered" if enabled else "disabled"]=ref
        print("registered" if enabled else "disabled",ref,flush=True)
    require(owned_p.isdisjoint(owned_c | reads_c) and owned_c.isdisjoint(reads_p),
            "inconsistent write ownership across startup classes")
    require(render(owned_p,owned_c)==TABLE.read_text(),"different Verus startup ownership table")
    if output:
        output.write_text(json.dumps(data,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--frontier",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.frontier)
