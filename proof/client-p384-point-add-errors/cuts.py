"""Follow the instructions after any reached helper reports zero or NULL."""
import hashlib
from pathlib import Path

import native_add as add
from width import Counterexample

HASH=hashlib.sha256(Path(add.__file__).read_bytes()).hexdigest()
FALLIBLE=set(add.LEAVES)-{"BN_CTX_start","BN_CTX_free","BN_CTX_end"}
NO_CUT=object()


def stage(expected):
    path=Path(add.__file__)
    source=path.read_bytes()
    if HASH!=expected:raise ValueError("different point-add native proof")
    # The proof-only hook is called on the actual live machine, after the inherited
    # operand checks and before the helper ABI return. The arithmetic shadow is
    # deliberately discarded on failure. No machine instruction is substituted.
    anchors=(
        ("def run(code,sym,table,method,case):","def run(code,sym,table,method,case,hook):"),
        ("            m.skip(lr,val)\n",
         "            response=hook(m,name,lr,goals,saved,gets,depth,maximum,out,case)\n"
         "            if response is not NO_CUT:return response\n"
         "            m.skip(lr,val)\n"))
    raw=source.decode()
    for old,new in anchors:
        if raw.count(old)!=1:raise ValueError("ambiguous inherited hook point")
        raw=raw.replace(old,new)
    restored=raw
    for old,new in reversed(anchors):restored=restored.replace(new,old)
    if restored.encode()!=source:raise ValueError("inherited proof failed restoration")
    env={**add.__dict__,"NO_CUT":NO_CUT}
    exec(compile(raw,path,"exec"),env)
    return env["run"]


def see(ledger):
    def observe(m,name,lr,goals,saved,gets,depth,maximum,out,case):
        if name in FALLIBLE:
            key=(name,lr)
            if key in ledger:raise ValueError("multiple visits to one site in point-addition path")
            coords=add.field_addresses(out)
            if name=="ossl_ec_GFp_simple_dbl":
                dest="point"
            elif name=="BN_CTX_get":
                dest="temporary allocation"
            else:
                register=1 if name.startswith("ossl_ec_GFp_mont_field_") else 0
                address=m.reg("x"+str(register)).evaluate()
                dest="XYZ"[coords.index(address)] if address in coords else "temporary"
            ledger[key]=dest
        return NO_CUT
    return observe


def failure(target,sym):
    def check(m,name,lr,goals,saved,gets,depth,maximum,out,case):
        if (name,lr)!=target:return NO_CUT
        before=len(m.reads);stores=len(m.writes);step=m.steps
        started=depth
        suffix=[]
        m.skip(lr,0)
        def fact(v,why):
            if not v.evaluate():raise Counterexample(why)
            if v.isSymbolized():goals.append(v)
        leaves={sym[n][0]:n for n in add.LEAVES}
        while (pc:=m.reg("pc").evaluate())!=add.RETURN:
            if m.steps-step>=140:raise Counterexample("error tail did not return")
            fact(m.reg("pc")==pc,"unbounded failure continuation")
            operation=leaves.get(pc)
            if operation:
                ret=m.reg("x30").evaluate()
                fact(m.reg("x30")==ret,"unbounded cleanup return")
                if operation=="BN_CTX_get":
                    # BN_CTX_get's documented sticky NULL applies until BN_CTX_end.
                    if name!="BN_CTX_get" or not depth or gets>=7:
                        raise Counterexample("unexpected helper after failure")
                    fact(m.reg("x0")==add.CTX,"wrong exhausted context");gets+=1
                elif operation=="BN_CTX_end":
                    fact(m.reg("x0")==(add.CTX if depth else 0),"wrong cleanup context")
                    suffix.append("end_frame" if depth else "end_null");depth=0
                elif operation=="BN_CTX_free":
                    fact(m.reg("x0")==0,"freed caller-owned context")
                    suffix.append("free_null")
                else:raise Counterexample("unexpected helper after failure")
                m.skip(ret,0)
            else:
                if pc not in m.code:raise Counterexample("unrecognized failure continuation")
                m.step(pc)
        if depth or (started and suffix.count("end_frame")!=1):
            raise Counterexample("unbalanced context")
        if name=="BN_CTX_get" and gets!=7:raise Counterexample("scratch exhaustion test bypassed")
        fact(m.reg("w0")==0,"failure returned success")
        fact(m.reg("sp")==add.STACK,"error return changed SP")
        fact(m.reg("pc")==add.RETURN,"wrong caller continuation")
        for i,x in enumerate(saved,19):fact(m.reg("x"+str(i))==x,"unrestored caller register")
        for address,n in [*m.reads[before:],*m.writes[stores:]]:
            a=address.evaluate()
            if not add.STACK-256<=a<=add.STACK-n:
                raise Counterexample("error tail accessed point or other nonframe storage")
            fact(address==a,"unbounded failure memory operand")
        m.check(*goals,*m.public_io)
        return {"tail_instructions":m.steps-step,"teardown":suffix}
    return check
