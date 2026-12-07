"""Replay frozen positive field bodies with a movable allocation model at their resize cuts."""
import inspect
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-blind-storage"))
import routes
from routes import A, TMP, FIELD, SQUARE, ENTRY_ENCODE, Value, constant, require


def specialize(function, changes, additions):
    """Replace only declared proof-cut clauses in memory; check byte restoration."""
    original = inspect.getsource(function)
    body = original
    for old, new in changes:
        if body.count(old) != 1:
            raise ValueError("ambiguous parent clause: " + old[:60])
        body = body.replace(old, new)
    restored = body
    for old, new in reversed(changes):
        restored = restored.replace(new, old)
    if restored != original:
        raise ValueError("parent source restoration failed")
    namespace = {**function.__globals__, **additions}
    exec(compile(body, inspect.getfile(function), "exec"), namespace)
    return namespace[function.__name__]


def resize(machine, obj, wanted, caps, pointers, pointer_terms, capacity_terms, moved):
    """Apply the native successful growth contract, including fresh backing and data copy."""
    require(machine.load(obj,64) == pointer_terms[obj] and machine.load(obj+12,32) == capacity_terms[obj],
            "capacity service received a different descriptor")
    if wanted <= caps[obj]:
        return False
    top = machine.addr(machine.load(obj+8,32))
    require(0 <= top <= caps[obj] < wanted <= 12, "growth requires an invalid BIGNUM")
    old = pointers[obj]
    new = machine.allocate_base(len(moved))
    machine.writable.extend([(obj,obj+24), (new,new+8*wanted)])
    machine.bounds[new]=wanted
    # Forget the previous contents if the external allocator recycled a base.
    # Even the zero-initialization of calloc is unnecessary for these routes.
    for i in range(wanted):
        machine.store(new+8*i,Value(17+i,64,f"allocation_{len(moved)}_{i}"))
    for i in range(top):
        machine.store(new+8*i,machine.load(old+8*i,64))
    if old:
        machine.retired.append((old, old+96))
    pointers[obj] = new
    caps[obj] = wanted
    pointer_terms[obj] = constant(new)
    capacity_terms[obj] = constant(wanted,32)
    machine.store(obj,pointer_terms[obj])
    machine.store(obj+12,capacity_terms[obj])
    moved.append((obj,wanted))
    return True


class MovingMachine(routes.EncodeMachine):
    def __init__(self,code,choices):
        super().__init__(code)
        self.retired=[]
        self.bounds={}
        self.choices=choices
        self.arities=[]

    def allocate_base(self, index):
        # A later allocation may return an already released base, including
        # a discarded product buffer of the same field invocation.
        candidates=[0x600000 + 0x1000*index, *(lo for lo,_ in self.retired)]
        self.arities.append(len(candidates))
        pick=self.choices[index] if index < len(self.choices) else 0
        if pick:
            self.retired.pop(pick-1)
        return candidates[pick]


    def check_live(self,p,n):
        if p<256 or any(lo < p+n and p < hi for lo,hi in self.retired):
            raise ValueError("native operation used unavailable backing")
        for start, words in self.bounds.items():
            if start<=p<start+96 and p+n>start+8*words:
                raise ValueError("operation exceeds current limb capacity")

    def load(self,p,n):
        self.check_live(p,n//8)
        return super().load(p,n)

    def store(self,p,v):
        self.check_live(p,v.size//8)
        return super().store(p,v)


def field_walker():
    # Keep all native arithmetic, aliasing and argument checks from #340.
    # Replace only its fixed-capacity provider with the successful moving one.
    return specialize(routes.resource_walk, [
        ("entry,a,b,shrink=None", "entry,a,b,out_capacity,product_capacity,null_objects,choices"),
        ("if shrink:caps[shrink[0]]=shrink[1]", """caps[dst]=out_capacity
    caps[TMP]=product_capacity
    if entry==FIELD:caps[B]=b
    if entry==SQUARE:caps[A]=a
    moved=[]
    for obj in null_objects:
        ptrs[obj]=0
        caps[obj]=0"""),
        ("machine=EncodeMachine(code)", "machine=MovingMachine(code,choices)"),
        ("    events=[];frames=[];active=[];requests=[];computed=False;normalized=False",
         "    machine.bounds.update({ptrs[o]:k for o,k in caps.items() if ptrs[o]})\n"
         "    events=[];frames=[];active=[];requests=[];computed=False;normalized=False"),
        ("if not 0<=n<=caps[obj]:raise ValueError('capacity too small for actual arithmetic request')",
         "resize(machine,obj,n,caps,ptrs,pointer_terms,cap_terms,moved)"),
        ("return ''.join(events),requests", "return ''.join(events),requests,moved,machine.arities")
    ], {"resize":resize,"MovingMachine":MovingMachine})


def cap_classes(initial_top,requests):
    # All legal initial capacities fall into intervals with these lower endpoints.
    # Every comparison is against one of the request constants on this fixed path.
    return sorted({initial_top, *(n for n in requests if n>=initial_top)})


def field_cases(code,pcs,shapes):
    walker=field_walker()
    count=0
    recycled=0
    growth_patterns=set()
    for entry,specification in shapes.items():
        for key,(expected_events,requests) in specification.items():
            a,b=map(int,key.split("/"))
            out=routes.OUT if entry==SQUARE else A
            dtop=0 if entry==SQUARE else a
            demands=lambda role:[num for kind,num in requests if kind==role]
            for dc,tc in product(cap_classes(dtop,demands("output")),cap_classes(0,demands("product"))):
                zero=set()
                if dc==0:zero.add(out)
                if tc==0:zero.add(TMP)
                if entry==FIELD and b==0:zero.add(routes.B)
                if entry==SQUARE and a==0:zero.add(A)
                keys=sorted(zero)
                for mask in range(1<<len(keys)):
                    null={k for i,k in enumerate(keys) if mask&(1<<i)}
                    expected=[]
                    caps={out:dc,TMP:tc}
                    for label,n in requests:
                        obj=TMP if label=="product" else out
                        if n>caps[obj]:
                            expected.append((obj,n))
                            caps[obj]=n
                    pending=[()]
                    while pending:
                        choices=pending.pop()
                        events,req,moved,arities=walker(code,pcs,entry,a,b,dc,tc,null,choices)
                        require(events==expected_events and list(map(list,req))==requests,
                                "resource schedule changed on growth")
                        require(expected==moved,"native transfers disagree with positive growth model")
                        if choices:
                            recycled+=1
                        for i in range(len(choices),len(arities)):
                            prefix=choices + (0,)*(i-len(choices))
                            pending.extend(prefix+(j,) for j in range(1,arities[i]))
                    growth_patterns.add(tuple("scratch" if o==TMP else "output" for o,_ in expected))
                    count+=1
    return {"positive_route_cases":count,"additional_recycled_base_cases":recycled,
            "move_patterns":sorted(map(list,growth_patterns))}
