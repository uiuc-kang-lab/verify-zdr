"""Inductive checks at the actual two-row wNAF accumulation loop."""
from mulpath import CTX, DIGITS, G, GROUP, OUT, POINTS, Q, Run, STACK, STORE, ZERO, plus, scale
from width import Counterexample

BASE=STACK-336
LENGTHS, POINTERS, TABLES, WINDOWS=(STORE+i*4096 for i in range(4))

def digit(code,sym,method,table,row,empty,neg,digit,exhausted=False):
    m=Run(code,sym);m.reg('x29',BASE+160);m.reg('sp',BASE)
    for ptr,v in [(BASE+16,CTX),(BASE+24,OUT),(BASE+32,TABLES),(BASE+72,2),
                  (BASE+136,LENGTHS),(BASE+128,WINDOWS),(GROUP,method),
                  (POINTERS+row*8,DIGITS[row]),(TABLES+8*row,STORE+0x8000+row*0x1000)]:
        m.mem(ptr,8,v)
    m.t.setConcreteMemoryAreaValue(method,table)
    m.reg('x9',2);m.reg('x19',int(empty));m.reg('x22',row);m.reg('x24',GROUP)
    m.reg('x26',POINTERS);m.reg('w27',int(neg));m.reg('x20',WINDOWS)
    j=m.reg('x21',17,True)
    m.put('x28',j+1)
    length=m.mem(LENGTHS+8*row,8,17 if exhausted else 30,'row_length')
    m.domain.extend([m.a.bvule(j,m.a.bv(384,64)),m.a.bvule(length,m.a.bv(385,64)),
                     m.a.bvuge(j,length) if exhausted else m.a.bvult(j,length)])
    if not exhausted:m.mem(DIGITS[row]+17,1,digit%256)
    point=(Q,G)[row]
    for i in range(8):
        ptr=STORE+0xb000+0x1000*row+64*i
        m.mem(STORE+0x8000+row*0x1000+8*i,8,ptr)
        m.nodes[ptr]=scale(2*i+1,POINTS[point])
    old=(1,0,0)
    if not empty:m.nodes[OUT]=old
    m.start(0x3c9914)
    m.at(0x3c9908)
    # Processed digit, then test end of this two-row column.
    m.step(0x3c9908);m.at(0x3c98ac if row else 0x3c9914)
    m.check(m.reg('x22')==row+1,m.reg('x21')==j,m.reg('x28')==j+1,
            m.reg('x26')==POINTERS,m.reg('x24')==GROUP,m.reg('x9')==2,
            m.reg('sp')==BASE,m.reg('x29')==BASE+160)
    digit_reads=[a for a,n in m.reads if n==1]
    if exhausted:
        if digit_reads:raise Counterexample('read past scalar digit array')
    else:
        if len(digit_reads)!=1:raise Counterexample('wrong scalar digit load count')
        m.check(digit_reads[0]==DIGITS[row]+j)
    newempty=m.pointer(19);newneg=m.pointer(27)
    if newempty!=int(empty and not digit) or newneg not in (0,1):
        raise Counterexample('invalid accumulator flags')
    logical=ZERO if newempty else scale(-1 if newneg else 1,m.nodes[OUT])
    prior=ZERO if empty else scale(-1 if neg else 1,old)
    if logical!=plus(prior,scale(digit,POINTS[point])):
        raise Counterexample('signed-digit recurrence does not hold')
    return m.steps


def column(code,sym,empty):
    m=Run(code,sym);m.reg('sp',BASE);m.reg('x24',GROUP);m.reg('x22',CTX)
    m.mem(BASE+24,8,OUT);m.mem(BASE+72,8,2)
    height=m.reg('x21',33,True);m.domain += [m.a.bvuge(height,m.a.bv(1,64)),m.a.bvule(height,m.a.bv(385,64))]
    m.reg('x9',2);m.reg('w19',int(empty));sign=m.reg('w27',0,True)
    m.nodes[OUT]=(1,0,0);m.start(0x3c98b8);m.at(0x3c9914)
    m.check(m.reg('x21')==height-1,m.reg('x28')==height,m.reg('x22')==0,m.reg('w27')==sign,
            m.reg('w19')==int(empty),m.reg('x24')==GROUP,m.reg('sp')==BASE)
    if m.nodes[OUT]!=((1 if empty else 2),0,0):raise Counterexample('incorrect column doubling')
    return m.steps


def more(code,sym,last):
    m=Run(code,sym);m.reg('sp',BASE);m.mem(BASE+16,8,CTX)
    height=m.reg('x28',1 if last else 20,True)
    m.domain+=[m.a.bvuge(height,m.a.bv(1,64)),m.a.bvule(height,m.a.bv(385,64)),
               height==1 if last else m.a.bvugt(height,m.a.bv(1,64))]
    m.start(0x3c98ac);m.at(0x3c9a90 if last else 0x3c98b8)
    return m.steps
