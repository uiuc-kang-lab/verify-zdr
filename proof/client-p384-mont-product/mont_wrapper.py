"""Call and storage correspondence for the native six-limb BIGNUM dispatch."""
from machine import Value,constant
from layout import LayoutMachine,initialize,abi,callee,require,SP
from words import EXIT

DEST,LEFT,RIGHT,MONT,CTX=(0x200000+i*0x1000 for i in range(5))
DATA={ptr:0x310000+i*0x100 for i,ptr in enumerate((DEST,LEFT,RIGHT,MONT))}
SHAPES=('disjoint','left','right','square','square-in-place')

def wrapper(code,pcs,mode,entry,ma=6,mb=6,expand=True):
    m=LayoutMachine(code);initialize(m)
    lhs=LEFT;rhs=LEFT if mode.startswith('square') else RIGHT
    dest={'disjoint':DEST,'left':LEFT,'right':RIGHT,'square':DEST,'square-in-place':LEFT}[mode]
    m.store(MONT+0x18,constant(DATA[MONT]));m.store(MONT+0x20,constant(6,32))
    for desc,top in ((lhs,ma),(rhs,mb)):
        m.store(desc,constant(DATA[desc]));m.store(desc+8,constant(top,32));m.store(desc+16,constant(0,32))
    # The actual output allocation may move; its successful capacity operation
    # supplies the post-expansion pointer, preserving any aliased input.
    m.store(dest,constant(DATA[dest]))
    m.writable=[(SP-256,SP),(dest+8,dest+12),(dest+16,dest+20)]
    for i,v in enumerate((dest,lhs,rhs,MONT,CTX)):m.set(f'x{i}',v)
    calls=[]
    def hook(mm,pc):
        args=lambda k:[m.addr(m.read(f'x{i}')) for i in range(k)]
        if pc==pcs['bn_wexpand']:
            require(args(2)==[dest,6],'incorrect allocation')
            callee(m,constant(dest if expand else 0));calls.append('capacity')
        elif pc==pcs['bn_mul_mont']:
            require(calls==['capacity'] and args(6)==[DATA[dest],DATA[lhs],DATA[rhs],DATA[MONT],MONT+0x48,6],'wrong native arguments')
            for i in range(6):m.store(DATA[dest]+8*i,Value(i,64,f'z{i}'))
            callee(m,constant(1));calls.append('raw')
        elif pc==pcs['bn_correct_top']:
            require(args(1)==[dest] and calls==['capacity','raw'] and m.load(dest+8,32).value==6 and m.load(dest+16,32).value==0,'wrong normalization')
            m.store(dest+8,Value(6,32,'canonical_top'));callee(m);calls.append('normalized')
        else:return False
        return True
    if ma!=6 or mb!=6:
        require(entry=='bn_mul_mont_fixed_top' and lhs!=rhs,'bad fallback class')
        m.run(pcs[entry],0x3a833c,hook);require(not calls and not m.guards,'short inputs took raw path');return
    m.run(pcs[entry],EXIT,hook);abi(m)
    require(not m.guards and m.read('w0').value==int(expand),'incorrect wrapper result')
    if not expand:
        require(calls==['capacity'],'failed capacity reached kernel');return
    normalized=entry=='BN_mod_mul_montgomery'
    require(calls==['capacity','raw']+(['normalized'] if normalized else []),'unexpected call sequence')
    require(m.load(dest+8,32)==(Value(6,32,'canonical_top') if normalized else constant(6,32)) and
            m.load(dest+16,32)==constant(0,32) and all(m.load(DATA[dest]+8*i,64).symbol==f'z{i}' for i in range(6)),
            'incorrect six-word destination')

def conversion_dispatch(code,pcs):
    # RR is the first BIGNUM inside BN_MONT_CTX, so X2 is retained as
    # the right factor while X3 becomes the pointer to that same context.
    for entry,target in [('bn_to_mont_fixed_top','bn_mul_mont_fixed_top'),('BN_to_montgomery','BN_mod_mul_montgomery')]:
        m=LayoutMachine(code);initialize(m)
        for i,v in enumerate((DEST,LEFT,MONT,CTX)):m.set(f'x{i}',v)
        m.run(pcs[entry],pcs[target]);abi(m)
        require([m.addr(m.read(f'x{i}')) for i in range(5)]==[DEST,LEFT,MONT,MONT,CTX] and not m.guards,
                'forward conversion argument mismatch')
    for entry in ('bn_from_mont_fixed_top','BN_from_montgomery'):
        sites=[pc for pc in range(pcs[entry],pcs[entry]+(132 if entry.startswith('bn_') else 140),4)
               if code[pc]==('bl',f'#0x{pcs["bn_from_montgomery_word"]:x}')]
        require(len(sites)==1,'separate inverse conversion routine changed')
