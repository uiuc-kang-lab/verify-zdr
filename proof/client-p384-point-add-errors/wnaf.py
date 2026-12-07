"""Connect a reported point-add failure to the native verifier's negative result."""
import importlib.util
from itertools import product
from pathlib import Path
import sys
import types

HERE=Path(__file__).resolve().parent
MUL_DIR=HERE.parent/"client-p384-point-mul"
sys.path.insert(0,str(MUL_DIR))
spec=importlib.util.spec_from_file_location("frozen_point_multiplication",MUL_DIR/"check.py")
frozen=importlib.util.module_from_spec(spec)
spec.loader.exec_module(frozen)
import mulpath as w
from width import Counterexample

CALLBACK_RETURN=0x7c00000
DISPATCH={"ERR_new","ERR_set_debug","ERR_set_error","BN_CTX_end"}
TABLE,ACCUMULATOR=0x3c9844,0x3c98f8


class Completed(Exception):
    def __init__(self,result):self.result=result


class Probe(w.Run):
    def __init__(self,code,sym,target,digits):
        super().__init__(code,sym)
        self.target=target;self.digits=digits;self.issued=0;self.fault=False
        self.owned={w.CTX:"context",w.OUT:"point"}
        self.extra={sym[n][0]:n for n in DISPATCH}
        self.free=[];self.rejected_at_mul=False;self.unwound=False;self.ctx_ended=0
        # The frozen multiplier uses the selected ECDSA call boundary. Construct
        # the actual outer ABI save frame with its own original prologue.
        self.saved=[self.reg(f"x{i}",0x6000000+32*i,True) for i in range(19,30)]
        self.reg("x30",CALLBACK_RETURN);self.reg("sp",w.STACK+112)
        self.start(sym["ossl_ecdsa_simple_verify_sig"][0])
        self.at(0x3cb954);self.check(self.reg("sp")==w.STACK)
        self.prologue_writes=list(self.writes)

    def retire(self,ptr,kind):
        if ptr and self.owned.pop(ptr,None)!=kind:
            raise Counterexample("freed foreign, duplicate or wrong-kind allocation")
        if ptr:self.free.append(kind)

    def one(self,pc):
        if self.fault and pc in (self.sym["EC_POINT_get_affine_coordinates"][0],0x3cbcc8):
            raise Counterexample("used product after failed addition")
        if self.fault and pc==0x3cbc88:
            self.check(self.reg("w0")==0)
            self.rejected_at_mul=True
        if self.fault and pc==0x3cbb9c:
            if self.reg("w20").evaluate()!=0xffffffff:raise Counterexample("callback lost negative status")
            self.check(self.reg("w20")==0xffffffff)
            self.unwound=True
        if pc==CALLBACK_RETURN:
            self.check(self.reg("w0")==0xffffffff,self.reg("sp")==w.STACK+112,
                       *(self.reg(f"x{i}")==v for i,v in enumerate(self.saved,19)))
            if self.owned or not self.fault or not self.rejected_at_mul or not self.unwound or self.ctx_ended!=1:
                raise Counterexample("incomplete verifier error cleanup")
            for address,n in self.reads[self.cut_read:]+self.writes[self.cut_write:]:
                raw=address.evaluate()
                if not (raw+n<=self.output or self.output+4096<=raw):
                    raise Counterexample("accessed failed point in arithmetic caller")
                self.check(address==raw)
            raise Completed({"released_points":self.free.count("point"),"released_arrays":self.free.count("array"),
                             "released_contexts":self.free.count("context"),"calls_before_fault":self.issued})
        if pc in self.extra:
            name=self.extra[pc];lr=self.pointer(30)
            if name=="BN_CTX_end":
                self.args(w.CTX)
                if lr!=0x3cbb8c:raise Counterexample("unexpected context end")
                self.ctx_ended+=1
            if not self.fault:raise Counterexample("unexpected pre-error side path")
            self.skip(lr,0)
            return
        name=self.by_pc.get(pc)
        if name is None:
            self.step(pc);return
        lr=self.pointer(30)
        if name=="EC_POINT_add":
            self.args(w.GROUP)
            if self.target[0]==lr-4:
                self.issued+=1
                if self.issued==self.target[1]:
                    if lr-4==ACCUMULATOR:
                        self.args(w.GROUP,w.OUT,w.OUT)
                        actual_row=0 if len(self.digits[1])==2 else 1
                        self.check(self.reg("w19")==0,self.reg("x22")==actual_row)
                        if self.nodes[self.pointer(3)]!=w.POINTS[(w.Q,w.G)[actual_row]]:
                            raise Counterexample("wrong accumulator row")
                    self.check(self.reg("x4")==w.CTX)
                    self.output=self.pointer(1)
                    self.cut_read=len(self.reads);self.cut_write=len(self.writes)
                    self.fault=True
                    # No content is required from the failed output point.
                    self.skip(lr,0)
                    return
        if self.fault and name not in ("EC_POINT_free","EC_POINT_clear_free","CRYPTO_free","BN_CTX_free"):
            raise Counterexample("continued multiplication after point-add failure")
        if name in ("EC_POINT_free","EC_POINT_clear_free","CRYPTO_free","BN_CTX_free"):
            ptr=self.pointer(0)
            kind="point" if name.startswith("EC_POINT") else ("context" if name=="BN_CTX_free" else "array")
            self.retire(ptr,kind)
            if self.fault and ptr in (w.CTX,w.OUT):
                if (name,lr) not in (("BN_CTX_free",0x3cbb94),("EC_POINT_free",0x3cbb9c)):
                    raise Counterexample("retired ECDSA resource at wrong call site")
                self.skip(lr,0);return
        if self.digits is not None and name=="BN_num_bits":
            row=len(self.got);bits=self.bits[row].getChildren()[-1]
            self.t.setConcreteVariableValue(bits.getSymbolicVariable(),len(self.digits[row]))
        if self.digits is not None and name=="bn_compute_wNAF":
            row=len(self.got);arr=self.digits[row]
            self.domain.append(self.lengths[row]==len(arr))
            self.domain.append(self.bits[row]==(1 if len(arr)==1 else 2))
            self.t.setConcreteVariableValue(self.lengths[row].getSymbolicVariable(),len(arr))
            for i,d in enumerate(arr):self.mem(w.DIGITS[row]+i,1,d%256)
        super().one(pc)
        if name in ("EC_POINT_new","CRYPTO_malloc_array","bn_compute_wNAF"):
            ptr=self.pointer(0)
            if not ptr or ptr in self.owned:raise Counterexample("non-fresh successful allocation")
            self.owned[ptr]="point" if name=="EC_POINT_new" else "array"


def run(code,sym,table,wq,wg,target,digits=None):
    # Reuse the frozen setup function verbatim; only its machine factory differs.
    factory=lambda c,s:Probe(c,s,target,digits)
    setup=types.FunctionType(w.setup.__code__,{**w.setup.__globals__,"Run":factory})
    try:
        if target[0]==TABLE:
            # A targeted table addition must leave setup through the failure
            # epilogue, before reaching the usual normalized-table boundary.
            setup(code,sym,frozen.GROUP_METHOD,table,wq,wg,False)
        else:
            machine=setup(code,sym,frozen.GROUP_METHOD,table,wq,wg,True)
            while machine.steps<4000:machine.one(machine.pointer_pc())
    except Completed as done:return done.result
    raise Counterexample("failed addition did not reach the callback return")


def image(elf):
    from dispatch import integration
    sym,code,table=frozen.image(elf)
    data=elf.read_bytes()
    rows,_=integration.native.elf.machine.symbols(data)
    for name in DISPATCH|{"CRYPTO_malloc","BN_CTX_get"}:
        row,=[r for r in rows if r["symbol"]==name]
        sym[name]=(row["address"],integration.native.elf._linked_data(data,row["address"],row["size"],5))
    return sym,code,table


def callers(elf):
    import scratch
    sym,code,table=image(elf)
    result={}
    for wq,wg in product(range(1,5),repeat=2):
        count=(1<<(wq-1))+(1<<(wg-1))-2
        for i in range(1,count+1):
            result[f"table_{wq}_{wg}_{i}"]=run(code,sym,table,wq,wg,(TABLE,i))
    # Ordinary scalar pairs (u2,u1)=(1,1) and (1,2). The second
    # example populates the accumulator on the preceding (G-only) column.
    for row,digits in ((1,([1],[1])),(0,([1],[0,1]))):
        result[f"digit_row_{row}"]=run(code,sym,table,1,1,(ACCUMULATOR,1),digits)
    tests=(
        ("ignored_table_failure",0x3c9848,"a0dbff34","1f2003d5",2,1,(TABLE,1),None,"continued multiplication after point-add failure"),
        ("continued_to_affine",0x3cbc88,"c0070034","1f2003d5",1,1,(ACCUMULATOR,1),([1],[1]),"used product after failed addition"),
        ("error_became_signature_match",0x3cbb80,"14008012","34008052",1,1,(ACCUMULATOR,1),([1],[1]),"callback lost negative status"),
        ("leaked_callback_output",0x3cbb98,"04eaff97","1f2003d5",1,1,(ACCUMULATOR,1),([1],[1]),"incomplete verifier error cleanup"))
    rejected={}
    for tag,pc,old,new,a,b,target,digits,reason in tests:
        if code[pc].hex()!=old:raise ValueError("different caller control site")
        try:run({**code,pc:bytes.fromhex(new)},sym,table,a,b,target,digits)
        except Counterexample as e:
            if str(e)!=reason:raise ValueError("unexpected caller control: "+str(e)) from e
            rejected[tag]=reason
        else:raise ValueError("missed "+tag)
    sticky={k:scratch.check(sym,k) for k in ("frame","pool","allocation")}
    return {"add_calls":{"odd_table":hex(TABLE),"accumulator":hex(ACCUMULATOR)},"multiply_status_branch":"0x3cbc88",
            "error_assignment":"0x3cbb80","callback_ret":"0x3cbac4","native_callback":"ossl_ecdsa_simple_verify_sig","verifier_signed_int":-1,"cases":result,"semantic_controls":rejected,"scratch_flag_checks":sticky}
