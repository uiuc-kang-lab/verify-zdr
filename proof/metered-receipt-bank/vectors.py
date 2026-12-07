"""Compare all stops of the compiled bank against an independent addressed SHA-256 receiver."""
from hashlib import sha256
import subprocess

def check(exe):
    a,b,c,d,e,f,g=(("7","2"),("7","3"),("8","2"),("8","3"),("7","1"),("9","0"),("10","0"))
    script=[]
    def do(cmd,key,*args):
        script.append((cmd,key,args))
    do("publish",a,1,5)
    for k in (c,b,a,d,e,f,g):do("register",k)
    do("header",a,"00");do("header",b,"0000f01aab");do("header",e,"0000");do("register",a)
    do("header",d,"00000019");do("header",f,"0000f01b");do("header",a,"00001aff");do("header",c,"00000020")
    do("header",g,"0000001b");do("fill",a,25,19);do("publish",a,1,5);do("fill",c,8,0)
    do("fill",b,61466-1,31);do("fill",g,33,77);do("publish",g,1,4);do("stop",e);do("stop",c)
    do("publish",b,1,36);do("fill",b,4,92);do("publish",b,1,0);do("publish",b,1,4);do("publish",b,0,5)
    do("publish",b,1,5);do("publish",b,1,5);do("publish",b,1,3);do("register",b);do("header",b,"0000001a")
    do("fill",a,5,61);do("publish",a,1,36);do("fill",b,0,0);do("publish",b,1,37);do("publish",b,1,36)
    do("register",c);do("body",c,"ffff");do("publish",c,1,36);do("register",d);do("register",e)
    do("header",f,"0000001a");do("stop",a);do("publish",a,1,36);do("stop",a)
    do("fill",g,2,0);do("publish",g,1,4)
    rows={};out=[];inputs=[];digest_log=[];counts={"registrations":0,"header_bytes":0,"body_bytes":0,"published":0}
    snapshots=[]
    def snapshot():
        return {**counts,"hash_calls":len(digest_log),"hash_input_bytes":sum(n for _,n in digest_log)}
    snapshots.append(snapshot())
    for op,k,args in script:
        inputs.append(" ".join(map(str,(op,*k,*args))))
        lane=rows.get(k);result="ignored"
        if op=="register":
            if lane is None:
                rows[k]={"head":b"","limit":None,"body":b"","sent":0,"dead":False}
                counts["registrations"]+=1;result="register 1"
            else:result="register 0"
        elif lane is not None and not lane["dead"]:
            if op=="stop":lane["dead"]=True;result="stopped"
            elif op=="header" and lane["limit"] is None:
                data=bytes.fromhex(args[0]);n=min(4-len(lane["head"]),len(data));lane["head"]+=data[:n]
                counts["header_bytes"]+=n;result=f"used {n}"
                if len(lane["head"])==4:
                    v=int.from_bytes(lane["head"],"big")
                    if 26<=v<=61466:lane["limit"]=v
                    else:lane["dead"]=True
            elif op in ("body","fill") and lane["limit"] is not None:
                data=(bytes.fromhex(args[0]) if op=="body" else bytes((args[1]+i)%256 for i in range(args[0])))
                n=min(lane["limit"]-len(lane["body"]),len(data));lane["body"]+=data[:n]
                counts["body_bytes"]+=n;result=f"used {n}"
            elif op=="publish" and args[0] and len(lane["body"])==lane["limit"] and lane["sent"]<=args[1]<=36:
                old=lane["sent"];stop=args[1]
                if old<=4<stop:digest_log.append((k,len(lane["body"])))
                wire=b"\0\0\0\x20"+sha256(lane["body"]).digest()
                result="sent "+wire[old:stop].hex();counts["published"]+=stop-old;lane["sent"]=stop
        out.append(result);snapshots.append(snapshot())
    for stop,snap in enumerate(snapshots):
        # An invalid command is placed immediately after the selected stopping boundary.
        data="\n".join(inputs[:stop]+["invalid"])+"\n"
        proc=subprocess.run([str(exe),str(stop)],input=data,text=True,capture_output=True,check=True)
        expected=out[:stop]+[f"hash {snap['hash_calls']} {snap['hash_input_bytes']}"]
        assert proc.stdout.splitlines()==expected,(stop,proc.stdout,expected)
        assert snap["hash_calls"]<=snap["registrations"] and snap["hash_input_bytes"]<=snap["body_bytes"]
        assert snap["published"]<=36*snap["registrations"]
    assert digest_log==[(b,61466),(a,26)]
    assert snapshots[-1]=={"registrations":7,"header_bytes":26,"body_bytes":61527,"published":76,
                           "hash_calls":2,"hash_input_bytes":61492}
    return {"prefixes":len(snapshots),"calls":len(script),"final":snapshots[-1],
            "digest_inputs":[[int(k[0]),int(k[1]),n] for k,n in digest_log],
            "standard_sha256_blocks":sum((n+72)//64 for _,n in digest_log),
            "unfinished_body_bytes":len(rows[c]["body"]),"completed_header_only_body_bytes":len(rows[g]["body"]),
            "emitted_sha256":sha256("\n".join(out).encode()).hexdigest()}
