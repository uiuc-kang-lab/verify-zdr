"""Read only routing/width metadata from the original archived signature executions."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows
from kernel import BASE,FAST
from stream import UPDATE,HW,CARRY

IV,STREAM,ECB,K1,K2=0x4f21d0,0x4f22b0,0x4f2614,0x4f2c48,0x4f2c68
OPS=(IV,STREAM,ECB,K1,K2)
PREF=(0x403098,0x4033c0,0x403484)
INIT=0x50da58
HOOK=0x4905f0
EXPAND=0x3f09a0
START,STOP=0x4f1fa8,0x4ef740


def trace(args,runner,path,cpu,wire):
    pcs=(*OPS,*PREF,START,STOP,0x445004,0x406d34,0x407898,INIT,0x50db38,0x50da78,0x56c2f0,
         0x4038c8,UPDATE,HW,CARRY,0x437a84,BASE,FAST,0x4038dc,HOOK,EXPAND,0x4f2c6c,0x3f0d00)
    p=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                ",".join(hex(pc)+"+4" for pc in pcs),"-D",path,runner],input=wire,capture_output=True,timeout=100)
    require((p.returncode,p.stdout,p.stderr)==(1,b"",b""),"archived signature verdict")
    rows=list(trace_rows(path))
    [(i,priv,buf)]=[(j,r[0],r[1]) for j,(pc,r) in enumerate(rows) if pc==0x445004 and r[9]==0x4f0d20 and r[2]==48]
    [(j,_)]=[(k,r) for k,(pc,r) in enumerate(rows[i:],i) if pc==START and r[30]==STOP
              and tuple(r[t] for t in range(5))==(priv,buf,48,0,0)]
    k=next(t for t in range(j+1,len(rows)) if rows[t][0]==STOP)
    require(rows[k][1][0]==1,"private 48-byte generation returned")
    body=rows[j+1:k]
    starts=[i for i,(pc,r) in enumerate(body) if pc in OPS]
    ops=[body[j][0] for j in starts]
    require(ops in ([IV,STREAM,ECB,K1,K2],[IV,STREAM,IV,STREAM,ECB,K1,K2]),"changed generate operation ordering")
    stream_ctx=None;stream_alg=None;ecb_alg=None;ecb_ctx=None;key=None;consumed=0
    widths=[];selected=[];caches=[]
    for i,end in zip(starts,starts[1:]+[len(body)]):
        pc,at=body[i];seg=body[i+1:end]
        def once(where):
            matches=[r for address,r in seg if address==where]
            require(len(matches)==1,"missing or repeated "+hex(where));return matches[0]
        if pc in (IV,K1,K2):
            require(at[1]==at[2]==0 and at[5]&0xffffffff==0xffffffff and once(PREF[0])[8]!=2
                    and once(PREF[1])[0]==once(PREF[1])[24] and not once(PREF[2])[8]&256,"persistent fetched encryption")
            init=once(INIT)
            if pc==IV:
                require(at[3]==0 and at[4]!=0 and once(0x406d34)[0] in (16,0xffffffff) and init[1]==init[2]==init[5]==0
                        and init[3]==at[4] and init[4]==16 and once(0x50da78)[8]&8,"real IV refresh fields")
                copies=[r for p,r in seg if p==0x56c2f0 and r[30] in (0x50daf8,0x50db30)]
                require([r[0] for r in copies]==[init[0]+32,init[0]] and all(r[1]==at[4] and r[2]==16 for r in copies),"saved and active IV copies")
                require(stream_ctx in (None,at[0]) and stream_alg in (None,init[0]),"changed segment context")
                stream_ctx=at[0];stream_alg=init[0];caches.append(once(0x406d34)[0]==16)
            else:
                hw=once(HOOK);physical=once(EXPAND)
                require(at[4]==0 and at[3]!=0 and once(0x407898)[8]==32 and not once(0x50db38)[8]&32 and init[2]==32
                        and init[3]==init[4]==init[5]==0 and init[0]==hw[0] and at[3]==init[1]==hw[1]==physical[0]
                        and hw[2]==32 and physical[1]==256 and physical[2]==hw[0]+192,"original final rekey")
                if pc==K1:
                    require(ecb_ctx==at[0] and ecb_alg==hw[0] and ecb_alg!=stream_alg,"same ECB instance");key=at[3]
                else:
                    require(at[0]==stream_ctx and hw[0]==stream_alg and key==at[3] and once(0x4f2c6c)[0]==1,"same CTR instance and new key")
        elif pc==STREAM:
            n=at[4];evp=once(0x4038c8);provider=once(UPDATE);hw=once(HW);carry=once(CARRY)
            require(n in (16,32,48) and at[0]==stream_ctx and at[1]==at[3]==buf+consumed and evp[9]==UPDATE
                    and provider[0]==hw[0]==stream_alg and evp[1]==evp[4]==buf+consumed and evp[3]==evp[5]==n
                    and (carry[0],carry[1],carry[2],carry[3],carry[4])==(at[3],at[1],n,stream_alg+192,stream_alg+32),"reached streamed output")
            kernel=carry[7];require(kernel in (BASE,FAST),"original hardware CTR kernel")
            chunks=[r for p,r in seg if p in (BASE,FAST)]
            off=0
            for h in chunks:
                require(h[0]==h[1]==buf+consumed+off and h[2] in (1,2,3) and h[3]==carry[3] and h[4]==carry[4]
                        and h[30]==0x437a88,"physical kernel buffers");off+=16*h[2]
            require(off==n and [r[8] for p,r in seg if p==0x437a84]==[kernel]*len(chunks)
                    and once(0x4038dc)[8]==n,"consumed full stream input")
            selected+=[hex(kernel)]*len(chunks);widths.append(n);consumed+=n
        else:
            evp=once(0x4038c8);ecb_ctx=at[0];ecb_alg=evp[0];physical=once(0x3f0d00)
            require(physical[3]==ecb_alg+192 and at[4]==physical[2]==48,"next state via original ECB")
    require(consumed==48,"full private draw")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),stream_bytes=widths,ctr32=selected,
                iv_width_cached_at_entry=caches,ready_iv_copies=2*len(widths),ecb_and_ctr_rekey_same_raw_bytes=True,status=1)


def run(args,root,work,client):
    p=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("historical_archive",p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);f=m.archive
    return FunctionType(f.__code__,f.__globals__|{"trace":trace},f.__name__,f.__defaults__,f.__closure__)(args,root,work,client)


def known_answers(args,work,here,linked,client):
    from check_primitive_vectors import build_linked_runner
    key=bytes.fromhex("603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4")
    iv=bytes.fromhex("f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
    msg=bytes.fromhex("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52ef")
    ct=bytes.fromhex("601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c52b0930daa23de94ce87017ba2d84988d")
    results={}
    for cpu,name in (("cortex-a53","aes_v8_ctr32_encrypt_blocks"),("max","aes_v8_ctr32_encrypt_blocks_unroll12_eor3")):
        where=work/cpu;where.mkdir()
        def entry(sym):return dict(symbol=sym,aliases=[],**linked[sym])
        exe=build_linked_runner(args.elf,where,args.clang,args.lld,
            {"expand":entry("aes_v8_set_encrypt_key"),"ctr":entry(name)},(here/"kat.S").read_text(),client)
        rows=[]
        for n in (1,2,3):
            for alias in (False,True):
                p=subprocess.run([args.qemu,"-cpu",cpu,exe],input=key+iv+msg+bytes((n,int(alias))),capture_output=True,timeout=30)
                require((p.returncode,p.stdout,p.stderr)==(0,ct[:16*n],b""),"SP 800-38A F.5.5 ciphertext")
                rows.append(dict(blocks=n,in_place=alias,ciphertext=p.stdout.hex()))
        results[cpu]=rows
    return results


def two_returns(args,root,work,raw,parent):
    # The predecessor's exact two-invocation runner compares all 192 returned
    # bytes to an independent AES implementation. Reuse just that public part.
    path=root/"proof/client-ctr-block-state/fixtures.py"
    spec=importlib.util.spec_from_file_location("public_two_draws",path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    fn=m.verify
    where=work/"two-draws";where.mkdir()
    public=FunctionType(fn.__code__,fn.__globals__|{"archive":lambda *args:None},
                        fn.__name__,fn.__defaults__,fn.__closure__)
    rows=public(args,root,path.parent,where,raw,parent["linked"])
    result={cpu:run["public_two_call_sha256"] for cpu,run in rows.items()}
    require(result=={cpu:row["public_two_call_sha256"] for cpu,row in parent["native"].items()},
            "different original two-return output/next-key/next-counter")
    return result
