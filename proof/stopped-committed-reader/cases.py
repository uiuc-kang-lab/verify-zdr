"""Replay public return shapes through independent reference and Rust byte queues."""
from collections import defaultdict
from hashlib import sha256
import subprocess

WIRE=bytes.fromhex("000000302a618a416cae1777886e1f4ad16b1fee48afeedef268c09376ce6b87f477366afbabac14d1af800d57b0d6af492d6d87")


def commit(owner, direction, b, cap=None):
    return f"commit {owner} {direction} {len(b) if cap is None else cap} {b.hex()}"


def reference(lines, limit, trigger, passive):
    sent=defaultdict(bytearray)
    used=defaultdict(int)
    pending={}
    half_closed=set()
    ended=set()
    observed=[]
    for row in lines:
        if len(observed)==limit:
            break
        op,owner,direction,*args=row.split()
        address=(owner,direction)
        head=f"{owner} {direction}"
        result=None
        if op=="commit":
            assert address not in half_closed
            fresh=bytes.fromhex(args[1])[:int(args[0])]
            if not fresh:
                continue
            sent[address].extend(fresh)
            item=f"commit {head} {fresh.hex()}"
        elif op=="issue":
            assert address not in pending and address not in ended and int(args[0])>0
            pending[address]=int(args[0])
            item=f"issue {head} {args[0]}"
        elif op=="try":
            n=min(int(args[0]),pending[address],len(sent[address])-used[address])
            if n==0:
                continue
            at=used[address]
            result=bytes(sent[address][at:at+n])
            used[address]+=n
            del pending[address]
            item=f"read {head} {result.hex()}"
        elif op=="shut":
            assert address not in half_closed
            half_closed.add(address)
            item=f"shut {head}"
        else:
            assert op=="eof" and address in half_closed and address in pending
            assert used[address]==len(sent[address]) and address not in ended
            ended.add(address)
            del pending[address]
            item=f"eof {head}"
        if not passive or address==("0","0") and (result is not None or op=="eof"):
            observed.append(item)
            if result and trigger >= 0 and trigger in result:
                break
    return observed


def run(exe, lines, limit=1000, trigger=-1, passive=False):
    return subprocess.run([exe,str(limit),str(trigger),"passive" if passive else "combined"],
                          input="\n".join(lines)+"\n",text=True,capture_output=True,timeout=6)


def scenarios():
    # Connection zero begins its read with a previous two-byte backlog. The remainder
    # is committed after issue, in between independently completed reads on other lanes.
    earlier=[commit(0,0,WIRE[:2]),commit(0,1,b"aba"),commit(1,0,b"xyz"),"issue 0 0 4",
             "issue 1 0 3","try 1 0 3","issue 0 1 3","try 0 1 3","try 0 0 4","issue 0 0 2",
             "try 0 0 0","try 0 0 2",commit(0,0,WIRE[2:4]+b"ignored",2),"try 0 0 2","issue 0 0 48"]
    held=earlier+["try 0 0 48"]
    body=held+[commit(0,0,WIRE[4:19]),commit(0,0,WIRE[19:]),"shut 0 0","try 0 0 48"]
    # A distinct fixture read request after all 52 bytes exercises generic FIFO EOF.
    eof=body+["issue 0 0 1","try 0 0 1","eof 0 0"]
    return {"pending":held,"closed_with_backlog":body,"reported_eof":eof,
            "alternate_future":held+[commit(0,0,b"B"*48),"try 0 0 48"],
            "same_octets_foreign": [commit(0,0,b"aaa"),commit(1,0,b"aba"),commit(0,1,b"baa"),
                 "issue 0 0 2","issue 1 0 2","issue 0 1 2","try 0 1 2","try 1 0 1","try 0 0 2"]}


def cases(exe,native_hash):
    assert sha256(WIRE).hexdigest()==native_hash
    summary={}
    calls=0
    for name,lines in scenarios().items():
        full=reference(lines,1000,-1,False)
        quiet=reference(lines,1000,-1,True)
        for passive,target in [(False,full),(True,quiet)]:
            for limit in range(len(target)+1):
                # At a reached limit malformed future input must not be requested.
                p=run(exe,lines+["malformed future"],limit,passive=passive)
                assert p.returncode==0 and p.stdout.splitlines()==target[:limit],(name,p.stderr)
                calls+=1
            for trigger in (0x30,0x2a,0x61,0x42):
                want=reference(lines,1000,trigger,passive)
                p=run(exe,lines,trigger=trigger,passive=passive)
                assert p.returncode==0 and p.stdout.splitlines()==want,(name,p.stderr)
                calls+=1
        summary[name]={"mixed_events":len(full),"addressed_read_events":len(quiet),
                       "read_only_sha256":sha256(("\n".join(quiet)+"\n").encode()).hexdigest()}
    empty_try=["issue 0 0 4","try 0 0 4"]
    drain=[commit(0,0,b"xyz"),"shut 0 0","issue 0 0 4"]
    for bad in (empty_try+["eof 0 0"],drain+["eof 0 0"],["shut 0 0","eof 0 0"]):
        assert run(exe,bad).returncode!=0
    words=scenarios()
    assert reference(words["pending"],1000,-1,True)==["read 0 0 0000","read 0 0 0030"]
    assert reference(words["reported_eof"],1000,-1,True)[-1]=="eof 0 0"
    assert reference(words["closed_with_backlog"],1000,-1,True)[-1]=="read 0 0 "+WIRE[4:].hex()
    assert reference(words["alternate_future"],2,-1,True)==reference(words["closed_with_backlog"],2,-1,True)
    return {"scenarios":summary,"stopped_comparisons":calls,"invalid_eof_rejections":3,
            "reference_second_frame_sha256":native_hash,"socket_or_native_execution_in_this_checker":False}
