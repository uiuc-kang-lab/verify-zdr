"""Cross-check the dispatcher against independent FIFO accounting and #478's honest header cuts."""
from collections import defaultdict
import hashlib
import subprocess

def check(ok,explanation):
    if not ok:
        raise ValueError(explanation)

def run(binary,text):
    return subprocess.run([binary],input=text,text=True,check=True,capture_output=True).stdout.splitlines()

def expected(pieces,limit):
    # Four lanes of capacity four. The fixture sends three foreign bytes before
    # the first own issue and returns two on that lane after the first own event.
    notices=[("c",3,b"\x08\x09\x0a")]
    for i,piece in enumerate(pieces):
        notices.append(("i",0,None))
        if piece:
            notices.extend([("c",0,piece),("r",0,len(piece))])
        else:
            notices.extend([("s",0,None),("e",0,None)])
        if i==0:
            notices.extend([("i",3,None),("r",3,2)])
    if not pieces or pieces[-1]:
        notices.append(("i",0,None))
    queues=defaultdict(bytearray)
    emitted=[]
    copies=delivered=processed=0
    for action,lane,data in notices:
        if len(emitted)>=limit:
            break
        processed+=1
        if action=="c":
            queues[lane].extend(data)
            check(len(queues[lane])<=4,"overflow in qualified example")
            copies+=len(data)
        if action=="r":
            check(len(queues[lane])>=data,"read before commit")
            seen=bytes(queues[lane][:data]);del queues[lane][:data]
            delivered+=data;copies+=data
            if lane==0:
                emitted.append(seen)
        if action=="e" and lane==0:
            emitted.append(b"")
    unread=sum(map(len,queues.values()))
    check(copies==2*delivered+unread and copies<=2*delivered+16,"work at wrong cut")
    return processed,copies,delivered,unread,emitted

def words(exe,baseline,parent,tcp):
    h=bytes.fromhex("00000030")
    native=tcp["observations"]
    groups={}
    for n in (0,1,2,4):
        row=native["half_closed_pairs"][str(n)]["A"]
        check(row["peek_sha256"]==hashlib.sha256(h[:n]).hexdigest(),"different public peek")
        start=0;parts=[]
        for demand,size in row["recvfrom"]:
            check(0<=size<=demand and demand>0,"different source return")
            parts.append(h[start:start+size]);start+=size
        check(start==n and row["kind"]=="eof_io_error","unqualified EOF")
        groups[f"eof{n}"]=parts
    a=native["staggered_pair"]
    check(a["A"]["recvfrom"][:2]==[[4,2],[2,2]] and a["pending"][-1]==["A",[2,2]],"different native pending")
    groups.update(split=[h[:2],h[2:]],pending=[h[:2]],header=[h])
    labels=lambda ps:" ".join(piece.hex() or "eof" for piece in ps)
    rows=[("matching_eof","eof2",0,3),("wrong_contents","split",1,5),("missing_eof","eof2",2,2),
          ("invented_eof_at_pending","pending",0,4),("matching_pending","pending",2,7),
          ("wrong_phase","split",3,2),("wrong_direction","split",4,1),("spurious_terminal","split",5,1),
          ("wrong_size","split",6,1),("missing_payload","header",7,2),("wrong_first_return","eof1",0,1),
          ("eof_before_first_byte","eof0",0,2)]
    jobs=[(limit,*row) for limit in (0,1,9) for row in rows]
    out=run(exe,"".join(f"{limit} {labels(groups[name])}\n" for limit,_,name,_,_ in jobs))
    check(len(out)==len(jobs),"missing ring case")
    direct=[];replayed=[];work={};tally={}
    for (limit,label,name,rank,weight),line in zip(jobs,out):
        n,steps,delivered,unread,pieces=expected(groups[name],limit)
        taken,copies,halt,word=line.split()
        observed=[] if word=="-" else [b"" if x=="eof" else bytes.fromhex(x) for x in word.split(",")]
        check((int(taken),int(copies),bool(int(halt)),observed)==(n,steps,len(pieces)>=limit,pieces),"different dispatched prefix")
        direct.append(f"{rank} {limit} {labels(groups[name])}\n")
        replayed.append(f"{rank} {limit} {labels(observed)}\n")
        entry=work.setdefault(str(limit),dict(tickets=0,copy_sum=0,delivered_sum=0,unread_sum=0,max_copies=0))
        entry["tickets"]+=weight;entry["copy_sum"]+=weight*steps;entry["delivered_sum"]+=weight*delivered
        entry["unread_sum"]+=weight*unread;entry["max_copies"]=max(entry["max_copies"],steps)
    full=run(baseline,"".join(direct));ring=run(baseline,"".join(replayed))
    check(len(full)==len(jobs) and full==ring,"#478's classifier, native vote or common simulator changed")
    for (limit,label,_,_,weight),line in zip(jobs,ring):
        cause,yes,model,*_=line.split()
        old=parent["runtime"]["reports"][str(limit)]
        check(cause==old["first"][label],"different frozen first disagreement")
        row=tally.setdefault(str(limit),dict(schedule=0,payload=0,native_yes=0,coded_yes=0))
        if cause!="aligned":
            row["payload" if cause.endswith(":payload") else "schedule"]+=weight
        row["native_yes"]+=weight*int(yes);row["coded_yes"]+=weight*int(model)
    for limit,record in tally.items():
        old=parent["runtime"]["reports"][limit]
        check(all(v==old[k] for k,v in record.items()),"different normalized count")
    return dict(comparisons=len(jobs),lanes=4,capacity_per_lane=4,workspace_cells=16,tallies=tally,
                work=work,resource_outcomes=["NoRoom","ShortOutput"],retry_preserved_bytes="0102",
                stopped_before_oversized_future=True,prior_terminal_and_open_cuts=True,native_reexecution=False)
