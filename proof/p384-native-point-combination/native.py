"""Extract the actual point operands and flag transitions at the native scheduler cuts."""
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys
from types import FunctionType


def require(test,message):
    if not test:
        raise ValueError(message)


def inject(fn, machine):
    return FunctionType(fn.__code__,fn.__globals__|{'Run':machine},fn.__name__,fn.__defaults__,fn.__closure__)


def extract(root,elf,tools=None):
    folder=root/'proof/client-p384-point-mul'
    sys.path.insert(0,str(folder))
    spec=importlib.util.spec_from_file_location('selected_point_driver',folder/'check.py')
    p=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(p)
    import loop
    import mulpath as m
    from triton import MemoryAccess
    sym,code,table=p.image(elf)
    class Observed(m.Run):
        def __init__(self,*args):
            super().__init__(*args)
            self.trace=[]
            Observed.last=self

        def one(self,pc):
            name=self.by_pc.get(pc)
            argc={'EC_POINT_copy':2,'EC_POINT_invert':3,'EC_POINT_add':5,'EC_POINT_dbl':4,
                  'ossl_ec_GFp_simple_blind_coordinates':3,'EC_POINT_set_to_infinity':2,
                  'ossl_ec_GFp_simple_points_make_affine':4}
            if name in argc:
                self.trace.append((name,hex(self.pointer(30)-4),[self.pointer(i) for i in range(argc[name])]))
            return super().one(pc)

    def primitive(calls, row):
        flags=[];indices=[];sites=[]
        for name,site,args in calls:
            if name=='EC_POINT_invert':
                require(args==[m.GROUP,m.OUT,m.CTX],'wrong sign target');flags.append('invert')
            elif name in ('EC_POINT_copy','EC_POINT_add'):
                if name=='EC_POINT_copy':
                    dst,entry=args;require(dst==m.OUT,'wrong copy target');flags.append('copy')
                else:
                    grp,dst,old,entry,ctx=args
                    require((grp,dst,old,ctx)==(m.GROUP,m.OUT,m.OUT,m.CTX),'wrong add inputs');flags.append('add')
                first=m.STORE+0xb000+0x1000*row
                require(entry>=first and (entry-first)%64==0 and (entry-first)//64<8,'other table/entry')
                indices.append((entry-first)//64)
            elif name=='ossl_ec_GFp_simple_blind_coordinates':
                require(args==[m.GROUP,m.OUT,m.CTX],'wrong blind target');flags.append('blind')
            else:
                raise ValueError('unexpected signed row call '+name)
            sites.append(site)
        require(len(indices)<=1,'multiple odd entries in one row')
        return flags,indices[0] if indices else -1,sites

    windows={}
    setup=inject(m.setup,Observed)
    for wq,wg in itertools.product(range(1,5),repeat=2):
        run=setup(code,sym,p.GROUP_METHOD,table,wq,wg,True)
        run.check(run.reg('w19')==1,run.reg('w27')==0)
        tree={m.Q:(0,1),m.G:(1,0)}
        expressions={m.Q:"Q",m.G:"G"}
        # Interpret the actual odd-table builder rather than accepting each
        # table cell as a pre-labelled odd power. No coefficient is read here.
        actions=[]
        for name,site,args in run.trace:
            if name=='EC_POINT_copy':
                dst,src=args;tree[dst]=tree[src];expressions[dst]=expressions[src];actions.append(['copy',site])
            elif name=='EC_POINT_dbl':
                grp,dst,src,ctx=args;require((grp,ctx)==(m.GROUP,m.CTX),'table double context')
                a,b=tree[src];tree[dst]=(2*a,2*b);expressions[dst]=['double',expressions[src]];actions.append(['dbl',site])
            elif name=='EC_POINT_add':
                grp,dst,l,r,ctx=args;require((grp,ctx)==(m.GROUP,m.CTX),'table add context')
                a,b=tree[l];c,d=tree[r];tree[dst]=(a+c,b+d);expressions[dst]=['add',expressions[l],expressions[r]];actions.append(['add',site])
            elif name=='ossl_ec_GFp_simple_points_make_affine':
                require(args==[m.GROUP,(1<<(wq-1))+(1<<(wg-1)),run.arrays[4],m.CTX],'wrong batch')
                actions.append(['batch',site])
            else:
                raise ValueError('unexpected table action '+name)
        def read(a):
            term=run.t.getMemoryAst(MemoryAccess(a,8))
            run.check(term==term.evaluate())
            return term.evaluate()
        contents=[];order=[]
        for row,width in enumerate((wq,wg)):
            base=read(run.arrays[3]+8*row)
            cells=[tree[read(base+8*i)] for i in range(1<<(width-1))]
            require(cells==[(0,2*i+1) if row==0 else (2*i+1,0) for i in range(len(cells))],
                    'incorrect constructed odd powers')
            contents.append(cells)
            order.append([expressions[read(base+8*i)] for i in range(len(cells))])
        windows[f'{wq},{wg}']=dict(actions=actions,cells=contents,expressions=order)
    cases=[]
    for row,empty,negative in itertools.product(range(2),(False,True),(False,True)):
        for digit in [None,0,*range(-15,0,2),*range(1,16,2)]:
            inject(loop.digit,Observed)(code,sym,p.GROUP_METHOD,table,row,empty,negative,digit or 0,digit is None)
            run=Observed.last
            actions,idx,sites=primitive(run.trace,row)
            cases.append(dict(row=row,empty=empty,negative=negative,digit=digit,
                              actions=actions,slot=idx,sites=sites,after_empty=bool(run.pointer(19)),
                              after_negative=bool(run.pointer(27))))
    def ops(run):
        return [[name,site] for name,site,_ in run.trace]
    cols=[];final=[]
    for empty in (False,True):
        inject(loop.column,Observed)(code,sym,empty)
        run=Observed.last
        require(all(args==[m.GROUP,m.OUT,m.OUT,m.CTX] for _,_,args in run.trace),'column double alias')
        cols.append(ops(run))
        for sign in (False,True):
            run=setup(code,sym,p.GROUP_METHOD,table,1,1,True)
            run.trace=[]
            ret=m.finish(run,empty,sign)
            require(ret['affine_return_pc']=='0x3cbca4','affine handoff changed')
            final.append(ops(run))
    # Change only the isolated decoded instruction map. The published ELF
    # remains the original input to the independent executable fixture.
    from width import Counterexample
    changes={}
    for label,pc,old,new in (
        ('affine_public_point_substitution',0x3cbc94,0xaa1803e1,0xaa1703e1),
        ('unexpected_affine_y_destination',0x3cbc98,0xaa1f03e3,0xaa1603e3),
        ('drop_final_inversion',0x3c9ab8,0x34ffff9b,0x17fffffc)):
        require(int.from_bytes(code[pc],'little')==old,'mutant is outside original instruction')
        changed=code|{pc:new.to_bytes(4,'little')}
        trial=setup(changed,sym,p.GROUP_METHOD,table,1,1,True)
        try:
            m.finish(trial,False,True)
        except Counterexample as error:
            changes[label]=dict(pc=hex(pc),reason=str(error))
        else:
            raise ValueError('unexpected accepted code substitution '+label)
    for last in (False,True):
        inject(loop.more,Observed)(code,sym,last)
    if tools:
        import mulvectors
        observations=mulvectors.run(elf,sym,*(str(path) for path in tools))
    else:
        observations={}
    inputs={}
    for module in tuple(sys.modules.values()):
        path=getattr(module,'__file__',None)
        if path and path.endswith('.py') and Path(path).resolve().is_relative_to(root):
            f=Path(path).resolve()
            inputs[str(f.relative_to(root))]=hashlib.sha256(f.read_bytes()).hexdigest()
    inputs[str((folder/'check.py').relative_to(root))]=hashlib.sha256((folder/'check.py').read_bytes()).hexdigest()
    import triton
    return dict(cases=cases,preparation=windows,columns=cols,final=final,inputs=inputs,
                native_mutants=changes,observations=observations,
                triton_sha256=hashlib.sha256(Path(triton.__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    print(json.dumps(extract(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3:]),sort_keys=True))
