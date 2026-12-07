"""Select the actual group methods and reduce copy, infinity and inversion to their smaller leaves."""
from triton import MemoryAccess
from binding import Calls
from mulpath import GROUP,OUT,Q,CTX,ORDER,RETURN,STACK
from width import Counterexample

ROUTES=('EC_POINT_copy','EC_POINT_dbl','EC_POINT_add','EC_POINT_invert','EC_POINT_set_to_infinity',
        'ossl_ec_GFp_simple_point_copy','ossl_ec_GFp_simple_point_set_to_infinity','BN_zero_ex',
        'ossl_ec_GFp_simple_invert','EC_POINT_is_at_infinity','ossl_ec_GFp_simple_is_at_infinity')
EXTRA=('BN_usub','BN_copy')

def replay(code,sym,method,table):
    counts={}
    for op,args,target in [
        ('dbl_in_place',(GROUP,OUT,OUT,CTX),'ossl_ec_GFp_simple_dbl'),
        ('dbl_table',(GROUP,OUT,Q,CTX),'ossl_ec_GFp_simple_dbl'),
        ('add_in_place',(GROUP,OUT,OUT,Q,CTX),'ossl_ec_GFp_simple_add'),
        ('add_table',(GROUP,OUT,Q,Q+512,CTX),'ossl_ec_GFp_simple_add'),
        ('copy',(OUT,Q),'ossl_ec_GFp_simple_point_copy'),
        ('infinity',(GROUP,OUT),'ossl_ec_GFp_simple_point_set_to_infinity'),
        *((n,(GROUP,OUT,CTX),'ossl_ec_GFp_simple_invert') for n in ('invert_finite','invert_y_zero','invert_infinity'))]:
        m=Calls(code);m.t.setConcreteMemoryAreaValue(method,table)
        m.mem(GROUP,8,method);m.mem(GROUP+32,4,715);m.mem(GROUP+64,8,ORDER)
        for pt in (OUT,Q,Q+512):
            m.mem(pt,8,method);m.mem(pt+8,4,715)
            for i,off in enumerate((16,24,32)):m.mem(pt+off,8,pt+192+i*24)
        m.mem(OUT+192+2*24+8,4,0 if op=='invert_infinity' else 1)
        m.mem(OUT+192+24+8,4,0 if op=='invert_y_zero' else 1)
        m.reg('sp',STACK);m.reg('x30',RETURN)
        for i,v in enumerate(args):m.reg(f'x{i}',v)
        name={'add':'EC_POINT_add','dbl':'EC_POINT_dbl','copy':'EC_POINT_copy',
              'infinity':'EC_POINT_set_to_infinity','invert':'EC_POINT_invert'}[op.split('_')[0]]
        m.start(sym[name][0]);m.until(sym[target][0]);m.check(*(m.reg(f'x{i}')==v for i,v in enumerate(args)))
        m.check(m.reg('sp')==STACK,m.reg('x30')==RETURN)
        if name=='EC_POINT_copy':
            flag=m.mem(Q+40,4,1,'z_is_one');nid=m.mem(Q+8,4,715,'source_curve')
            for off,lr in ((16,0x3d3410),(24,0x3d3420),(32,0x3d3430)):
                m.until(sym['BN_copy'][0]);dst=OUT+192+(off-16)*3;src=Q+192+(off-16)*3
                m.check(m.reg('x0')==dst,m.reg('x1')==src,m.reg('x30')==lr)
                m.skip(lr,dst)
            m.until(RETURN)
            m.check(m.reg('x0')==1,m.t.getMemoryAst(MemoryAccess(OUT+40,4))==flag,
                    m.t.getMemoryAst(MemoryAccess(OUT+8,4))==nid)
        elif op=='infinity':
            m.until(RETURN)
            m.check(m.reg('x0')==1,m.t.getMemoryAst(MemoryAccess(OUT+40,4))==0,
                    m.t.getMemoryAst(MemoryAccess(OUT+192+2*24+8,4))==0,
                    m.t.getMemoryAst(MemoryAccess(OUT+192+2*24+16,4))==0)
        elif op=='invert_finite':
            m.until(sym['BN_usub'][0])
            y=OUT+192+24
            m.check(m.reg('x0')==y,m.reg('x1')==ORDER,m.reg('x2')==y,
                    m.reg('x30')==RETURN,m.reg('sp')==STACK)
        elif op.startswith('invert'):
            m.until(RETURN);m.check(m.reg('w0')==1)
        counts[op]=m.steps
    return counts
