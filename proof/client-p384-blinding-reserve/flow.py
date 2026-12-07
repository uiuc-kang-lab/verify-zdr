"""Recover the physical generator slot and its scratch-producing batch calls."""
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import inspect
from unittest.mock import patch
import sys
from types import FunctionType

root=Path(sys.argv[2]).resolve()
elf=Path(sys.argv[3])
change=sys.argv[4] if len(sys.argv)>4 else None


def require(ok,why):
    if not ok:raise ValueError(why)


def source(folder,name):
    path=root/"proof"/folder/"check.py"
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    sys.modules[name]=m
    spec.loader.exec_module(m)
    return m


def replace(code,pc,old,new):
    require(int.from_bytes(code[pc],"little")==old,"different original control word")
    return code|{pc:new.to_bytes(4,"little")}


def generator():
    sys.path.insert(0,str(root/"proof/client-p384-mont-context"))
    import binding_context as b
    from linked_context import Image
    im=Image(elf)
    # The original named constructor, duplicate and final attached key group
    # all execute from their pinned native instructions and leaf interfaces.
    # Check the actual stored generator in each completed group.
    checked=[]
    def observe(machine,g):
        b.group_fields(machine,g)
        point=machine.load(g+8)
        z=machine.load(point+32)
        require(point and z and machine.number(z)==b.R%b.P and machine.load(z+8,4)==3,
                "physical encoded generator Z in the completed group")
        require(machine.load(point+40,4)==1,"group-generator affine hint")
        checked.append(True)
    fn=FunctionType(b.named.__code__,b.named.__globals__|{"group_fields":observe})
    fn(im)
    require(checked==[True,True,True],"missing final attached generator")
    return dict(group_generator_offset=8,point_Z_offset=32,Z_top=3,Z_hex=hex(b.R%b.P))


def tables():
    p=source("client-p384-point-mul","original_table")
    import mulpath as m
    import loop
    from triton import MemoryAccess
    sym,code,tab=p.image(elf)
    # Record the latest physical writer of every table point. Equality of
    # abstract group elements alone would not identify an affine generator.
    class Observe(m.Run):
        def __init__(self,*args):
            super().__init__(*args)
            self.last_writer={}
            self.saw_batch=False
            self.after=[]; Observe.last=self
        def one(self,pc):
            name=self.by_pc.get(pc)
            if name in ("EC_POINT_copy","EC_POINT_add","EC_POINT_dbl"):
                dest=self.pointer(0 if name=="EC_POINT_copy" else 1)
                self.last_writer[dest]=(name,self.pointer(1) if name=="EC_POINT_copy" else None)
            if name== "ossl_ec_GFp_simple_points_make_affine":
                self.args(m.GROUP,sum(1<<(w-1) for w in self.widths),self.arrays[4],m.CTX)
                require(self.pointer(30)==0x3c9884,"table call continuation")
                self.saw_batch=True
            elif self.saw_batch and name:self.after.append(name)
            super().one(pc)

    def use(fn,*args):
        f=FunctionType(fn.__code__,fn.__globals__|{"Run":Observe},fn.__name__,fn.__defaults__,fn.__closure__)
        return f(*args)

    pairs={}
    for q,g in itertools.product(range(1,5),repeat=2):
        run=use(m.setup,code,sym,p.GROUP_METHOD,tab,q,g,True)
        index=1<<(q-1); n=index+(1<<(g-1))
        def word(addr):
            r=run.t.getMemoryAst(MemoryAccess(addr,8));run.check(r==r.evaluate());return r.evaluate()
        ptr=word(run.arrays[4]+8*index)
        require(run.last_writer[ptr]==("EC_POINT_copy",m.G),"generator table point physically last written by copy")
        require(not run.after and run.saw_batch,"additional helper after batch")
        require(word(run.arrays[3]+8)==run.arrays[4]+8*index,"generator row starts in batch array")
        pairs[f"{q}/{g}"]=[index,n]
    # Any empty accumulator executes neither doubling nor inversion. Until its
    # first nonzero digit no context-taking helper intervenes; only the actual
    # successful point copy precedes the selected blinding call in that row.
    for row,negative in itertools.product((0,1),repeat=2):
        for digit in [None,0,*range(-15,0,2),*range(1,16,2)]:
            use(loop.digit,code,sym,p.GROUP_METHOD,tab,row,True,bool(negative),digit or 0,digit is None)
            calls=[n for n,_ in Observe.last.calls]
            expect=["EC_POINT_copy","ossl_ec_GFp_simple_blind_coordinates"] if digit else []
            require(calls==expect,"context user before first copy and blinding: "+str(calls))
    use(loop.column,code,sym,True)
    require(not Observe.last.calls,"double on empty column")
    return pairs


def batch():
    p=source("client-p384-batch-affine","original_batch")
    import loops as m
    from triton import MemoryAccess
    sym,code,tab=p.image(elf)
    if change=="wrong_square_destination":
        code=replace(code,0x3d4bbc,0xaa1903e1,0xaa1a03e1)
    class Batch(m.Trace):
        def __init__(self,*args,index):
            self.index=index
            self.facts=[]
            self.frames=[]
            self.after_rev=set()
            super().__init__(*args)
        def original(self,i,j):
            if (i,j)==(self.index,2):return m.R
            return super().original(i,j)
        def set_value(self,p,v):
            super().set_value(p,v)
            if v==m.R:self.mem(p+8,4,3)
        def leaf(self,pc,name):
            site=self.ptr('x30')-4
            if self.facts:
                permitted={"BN_mod_mul_montgomery","BN_copy","BN_CTX_end","BN_clear_free","CRYPTO_free","BN_CTX_free"}
                require(name in permitted,"unframed helper after generator reverse")
                self.after_rev.add(name)
                if name=="BN_copy":
                    require(self.ptr("x0") in {m.coord(i,2) for i in range(self.n)},"batch copy overwrote scratch")
                if name=="BN_mod_mul_montgomery":
                    dest=self.ptr("x0")
                    require(dest in {m.T0,m.T1,*[m.coord(i,j) for i in range(self.n) for j in (0,1)]},
                            "field result writes an unowned record")
            if name=='BN_CTX_start':
                self.frames.append([])
            elif name=='BN_CTX_get':
                o={0x3d4868:m.T0,0x3d4874:m.T1,0x3cc994:m.EXP}[site]
                self.frames[-1].append(o)
            elif name=='BN_CTX_end':
                frame=self.frames.pop()
                require(frame in ([m.EXP],[m.T0,m.T1]),"unbalanced context release")
            elif name=='BN_mod_mul_montgomery':
                dst,a,b=self.ptrargs(3)
                z=m.coord(self.index,2)
                if site==0x3d49f0 and dst==m.T1 and a==m.prod(self.index-1):
                    require(b==m.T0 and self.frames==[[m.T0,m.T1]],"generator reverse destination or context")
                    self.facts.append("reverse product into second borrowed number")
                if site==0x3d4bc8 and a==z:
                    require(dst==m.T0 and b==z and self.frames==[[m.T0,m.T1]],"generator square destination or context")
                    require(self.values[z]==m.R,"generator reciprocal has different field value")
                    r=self.t.getMemoryAst(MemoryAccess(z+8,4))
                    self.check(r==3)
                    self.facts.append("three-word square into first borrowed number")
            super().leaf(pc,name)

    outputs={}
    for q,g in itertools.product(range(1,5),repeat=2):
        index=1<<(q-1); n=index+(1<<(g-1))
        # Since both bases are finite nonidentity and table coefficients
        # are odd numbers 1..15 below the prime order, all entries are finite.
        v=Batch(code,sym,p.GROUP_METHOD,tab,n,0,index=index)
        # Non-generator coordinates are independent field variables. Laurent
        # monomial exponents record the actual multiplications and inversions.
        for j,arg in enumerate((m.GROUP,n,m.POINTS,m.CTX)):v.put("x"+str(j),arg)
        v.start(sym[m.BATCH][0]);v.run(m.RET);v.check(v.reg("x0")==1)
        require(not v.frames and v.facts==["reverse product into second borrowed number",
                "three-word square into first borrowed number"],"missing retained storage sites: "+str(v.facts))
        require(v.after_rev=={"BN_mod_mul_montgomery","BN_copy","BN_CTX_end","BN_clear_free","CRYPTO_free","BN_CTX_free"},"suffix helper set")
        require(v.allocated==v.freed and len(v.freed)==n,"batch release")
        outputs[f"{q}/{g}"]=dict(generator_index=index,table_points=n,steps=v.steps)
    return outputs


def shapes():
    sys.path.insert(0,str(root/"proof/client-p384-blind-storage"))
    import check_storage as storage
    import routes
    names=tuple(dict.fromkeys((*routes.SYMS,*storage.GUEST,"bn_sub_words")))
    with patch.object(routes.base,"FUNCS",names):
        entries,code=routes.base.linked(elf)
    pcs=routes.parent.PCs(entries)
    result={}
    for n,pairs in ((routes.ENTRY_ENCODE,[(a,6) for a in range(1,7)]),
                    (routes.SQUARE,[(a,a) for a in range(7)]),
                    (routes.FIELD,list(itertools.product(range(7),repeat=2)))):
        result[n]={f"{a}/{b}":routes.resource_walk(code,pcs,n,a,b) for a,b in pairs}
    # In the generator's reverse pass the output scratch is separate from
    # both sources. The blinder's multiplication writes its left operand.
    # Replay the former layout too, reusing every original instruction and
    # reversing the single destination choice byte-for-byte as a check.
    text=inspect.getsource(routes.resource_walk)
    old="dst=OUT if same else A";new="dst=OUT if same or entry==FIELD else A"
    require(text.count(old)==1 and text.replace(old,new).replace(new,old)==text,"separate destination source anchor")
    env=dict(vars(routes))
    exec(compile(text.replace(old,new),"<separate batch product>","exec"),env)
    for a,b in itertools.product(range(7),repeat=2):
        trace=env["resource_walk"](code,pcs,routes.FIELD,a,b)
        require(trace==result[routes.FIELD][f"{a}/{b}"],"separate-output reverse schedule")
    return result


if __name__=="__main__":
    result={"tables":tables,"batch":batch,"shapes":shapes,"generator":generator}[sys.argv[1]]()
    files={}
    for mod in tuple(sys.modules.values()):
        f=getattr(mod,"__file__",None)
        if f and f.endswith(".py"):
            path=Path(f).resolve()
            if path.is_relative_to(root):files[str(path.relative_to(root))]=hashlib.sha256(path.read_bytes()).hexdigest()
    print(json.dumps(dict(result=result,inputs=files)))
