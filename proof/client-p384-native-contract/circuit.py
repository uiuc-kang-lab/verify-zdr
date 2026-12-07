"""Recover physical producer identities for both operands of every native Montgomery product."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys


def require(ok,message):
    if not ok: raise ValueError(message)


def circuit(root,elf):
    parent=root/'proof/client-p384-inverse-window'
    sys.path.insert(0,str(parent))
    loader=importlib.util.spec_from_file_location("upstream_inverse_window",parent/'check.py')
    driver=importlib.util.module_from_spec(loader);loader.loader.exec_module(driver)
    import schedule as m
    img=elf.read_bytes()
    src,rom=driver.linked(img)
    ops=driver.code(src)
    class Observed(m.Runner):
        def origin(self,p):
            row=[self.memory(p+8*i,8) for i in range(6)]
            if all(isinstance(w,int) for w in row):
                require(sum(w<<(64*i) for i,w in enumerate(row))==m.RADIX-self.n,"unrecognized constant output")
                return 0
            require(all(id(w) in self.producers for w in row),"limb without a native producer")
            origins=[self.producers[id(w)] for w in row]
            node=origins[0][0][0]
            require(all(old is row[i] and pair==(node,i) for i,(pair,old) in enumerate(origins)),
                    "native limbs selected from different producer results")
            return node

        def assign(self,p,node):
            for i in range(6):
                word=self.memory(p+8*i,8)
                require(isinstance(word,m.Limb) and id(word) not in self.producers,"unexpected numerical write")
                self.producers[id(word)]=((node,i),word)

        def call_routine(self,pc,name):
            if self.failing:
                return super().call_routine(pc,name)
            if name==m.CORE:
                destination,aa,bb=[self.get(f'x{i}') for i in range(3)]
                a,b=self.origin(aa),self.origin(bb)
                require(self.get('x5')==6,"changed physical core width")
                super().call_routine(pc,name)
                self.assign(destination,len(self.program)+2)
                self.program.append((a,b))
                return
            if name==m.TO:
                target=self.get('x0')
                super().call_routine(pc,name)
                self.assign(self.memory(target,8),1)
                return
            if name==m.FROM:
                require(self.get('x0')==m.OUT,"changed original decode destination")
                target=self.get('x1')
                self.result_node=self.origin(self.memory(target,8))
            return super().call_routine(pc,name)

    observations=[]
    for alignment in (0,16,32,48):
        vm=Observed(ops,src,driver.N,rom,alignment)
        vm.producers={};vm.program=[];vm.result_node=None
        out=vm.verify()
        require(len(vm.program)==out['six_word_core_calls']==486 and vm.result_node==487,"complete arithmetic DAG")
        observations.append((vm.program,vm.result_node))
    require(all(x==observations[0] for x in observations),"stack alignment changed data dependencies")
    ops,final=observations[0]
    exponents=[0,1]
    for a,b in ops:exponents.append(exponents[a]+exponents[b])
    require(exponents[final]==driver.N-2,"actual returned exponent differs")
    inputs={str((parent/'check.py').relative_to(root)):hashlib.sha256((parent/'check.py').read_bytes()).hexdigest()}
    trace_files = {line.rsplit(None, 1)[-1] for line in Path('/proc/self/maps').read_text().splitlines() if 'libLLVM.so.19.1' in line}
    llvm, = trace_files
    for mod in tuple(sys.modules.values()):
        file=getattr(mod,"__file__",None)
        if file and file.endswith('.py') and Path(file).resolve().is_relative_to(root):
            p=Path(file).resolve();inputs[str(p.relative_to(root))]=hashlib.sha256(p.read_bytes()).hexdigest()
    # A different previous result with the same limb count is not interchangeable
    # with the final table operand. Execute the incorrect arithmetic at s=2.
    wrong = ops[:-1] + [(ops[-1][0], 0)]
    changed = [0, 1]
    for left, right in wrong:
        changed.append(changed[left] + changed[right])
    require(pow(2,changed[final],driver.N) != pow(2,-1,driver.N),
            "lost final operand did not falsify the inverse")
    return dict(program=ops,result=final,order=driver.N,digits=out['digits'],inputs=inputs,
                llvm_sha256=hashlib.sha256(Path(llvm).read_bytes()).hexdigest(),
                substituted_last_operand=dict(node=final,from_node=ops[-1][1],to_node=0,
                                              observed_wrong_value=hex(pow(2,changed[final],driver.N))))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('elf',type=Path)
    a=p.parse_args();print(json.dumps(circuit(a.root,a.elf),sort_keys=True))
