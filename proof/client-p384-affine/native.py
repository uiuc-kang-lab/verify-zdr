"""AArch64 callback, affine dispatcher and Montgomery method, with BN call contracts."""
from binding import Calls, STACK
from width import Counterexample

G, POINT, OUT, CTX, FIELD, MONT, PX, PZ, ORDER, REDUCED = [
    0x4100000 + 0x1000 * n for n in range(10)]
TMP = [0x4200000 + 0x1000 * n for n in range(5)]
DIGITS = 0x4300000
EXEC = ('ossl_ecdsa_simple_verify_sig', 'EC_POINT_get_affine_coordinates', 'EC_POINT_is_at_infinity',
        'ossl_ec_GFp_simple_point_get_affine_coordinates', 'ossl_ec_GFp_simple_is_at_infinity',
        'ossl_ec_GFp_mont_field_decode', 'ossl_ec_GFp_mont_field_inv', 'ossl_ec_GFp_mont_field_mul',
        'BN_is_zero', 'BN_is_one')
EXTERNAL = ('BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free','BN_from_montgomery',
            'BN_set_word','BN_sub','BN_mod_exp_mont','BN_mod_sqr','BN_mod_mul_montgomery',
            'ERR_new','ERR_set_debug','ERR_set_error','BN_nnmod')
CASES = ('unit_z','general_z','general_multilimb_z','infinity','incompatible_method','incompatible_nid',
         'missing_mont','outer_temp_failure','decode_z_failure','decode_x_failure',
         'inner_temp_failure','set_word_failure','subtract_failure','exp_failure','zero_inverse',
         'square_failure','multiply_failure')


def predicates(code,sym):
    """All well-formed BIGNUM inputs, with path partition also covering arbitrary top/sign fields."""
    results={}
    for case in ('zero','different_top','different_low','unit_or_negative'):
        m=Calls(code)
        m.reg('x0',OUT); m.reg('x30',0x7100000)
        top=m.mem(OUT+8,4,1 if case in ('different_low','unit_or_negative') else 0,'top')
        m.mem(OUT,8,DIGITS)
        limb=m.mem(DIGITS,8,2 if case=='different_low' else 1,'low')
        sign=m.mem(OUT+16,4,0,'sign')
        if case=='zero':
            expected=top==0
        else:
            expected=m.a.land([top==1,limb==1,sign==0])
            m.domain += [top!=1] if case=='different_top' else [top==1,limb!=1 if case=='different_low' else limb==1]
        m.start(sym['BN_is_zero' if case=='zero' else 'BN_is_one'][0])
        m.until(0x7100000)
        m.check(m.reg('w0')==m.a.ite(expected,m.a.bv(1,32),m.a.bv(0,32)))
        results[case]=m.steps
    return results


def run_path(code,sym,method,table,case):
    m=Calls(code)
    m.t.setConcreteMemoryAreaValue(method,table)
    m.mem(G,8,method);m.mem(POINT,8,method+(8 if case=='incompatible_method' else 0))
    m.mem(G+32,4,715);m.mem(POINT+8,4,716 if case=='incompatible_nid' else 715)
    m.mem(G+64,8,FIELD);m.mem(G+120,8,0 if case=='missing_mont' else MONT)
    m.mem(POINT+16,8,PX);m.mem(POINT+32,8,PZ);m.mem(STACK+8,8,OUT)
    m.reg('sp',STACK);m.reg('x21',G);m.reg('x24',POINT);m.reg('x19',CTX)
    m.reg('x22',REDUCED);m.reg('x25',ORDER)
    ok=m.reg('w0',1,True);m.domain.append(ok!=0)
    enc_top=m.mem(PZ+8,4,0 if case=='infinity' else 6,'encoded_z_top')
    m.domain += [enc_top==0 if case=='infinity' else enc_top!=0]
    unit=case in ('unit_z','decode_x_failure')
    # Outputs of the BN contracts are canonical ordinary BIGNUMs. Here any
    # choice between the native is_one predicate's proven partitions gives the
    # same control decision. The two non-unit limb layouts are proved separately.
    m.mem(TMP[0],8,DIGITS)
    top=m.mem(TMP[0]+8,4,6 if case=='general_multilimb_z' else 1,'decoded_top')
    m.domain += [top!=1 if case=='general_multilimb_z' else top==1]
    low=m.mem(DIGITS,8,1 if unit else 2,'decoded_low')
    m.domain += [low==1 if unit else low!=1]
    m.mem(TMP[0]+16,4,0)
    inv_top=m.mem(TMP[1]+8,4,0 if case=='zero_inverse' else 6,'inverse_top')
    m.domain += [inv_top==0 if case=='zero_inverse' else inv_top!=0]
    m.start(0x3cbc88)
    extern={sym[n][0]:n for n in EXTERNAL}
    reservations=0;depth=0; transfers=[]
    sites={
      0x3d360c:('BN_from_montgomery',[TMP[0],PZ,MONT,CTX],'decode_z_failure'),
      0x3d3644:('BN_from_montgomery',[OUT,PX,MONT,CTX],'decode_x_failure'),
      0x3cc9a8:('BN_set_word',[TMP[4],2],'set_word_failure'),
      0x3cc9bc:('BN_sub',[TMP[4],FIELD,TMP[4]],'subtract_failure'),
      0x3cc9dc:('BN_mod_exp_mont',[TMP[1],TMP[0],TMP[4],FIELD,CTX,MONT],'exp_failure'),
      0x3d36ac:('BN_mod_sqr',[TMP[2],TMP[1],FIELD,CTX],'square_failure'),
      0x3d3758:('BN_mod_mul_montgomery',[OUT,PX,TMP[2],MONT,CTX],'multiply_failure')}
    success=case in ('unit_z','general_z','general_multilimb_z')
    expected_end=sym['BN_nnmod'][0] if success else 0x3cbd9c
    while (pc:=m.t.getConcreteRegisterValue(m.t.registers.pc))!=expected_end:
        if len(m.visited)>350:raise ValueError('unexpected affine path')
        if pc==sym['EC_POINT_get_affine_coordinates'][0] or pc==sym['ossl_ec_GFp_simple_point_get_affine_coordinates'][0]:
            m.check(*(m.reg(f'x{i}')==v for i,v in enumerate((G,POINT,OUT,0,CTX))))
        if pc==0x3cbca4:
            m.check(m.reg('w0')==int(success),m.reg('sp')==STACK)
        if pc in extern:
            name=extern[pc]; lr=m.t.getConcreteRegisterValue(m.t.registers.x30)
            m.check(m.reg('x30')==lr)
            if lr in sites:
                required,args,failure=sites[lr]
                if name!=required:raise ValueError('incorrect helper target')
                m.check(*(m.reg(f'x{i}')==v for i,v in enumerate(args)))
                result=int(case!=failure)
                transfers.append(f'{lr-4:#x} {name}')
            elif name=='BN_CTX_get':
                m.check(m.reg('x0')==CTX)
                # Failed gets remain failed until BN_CTX_end.
                result=0 if ((case=='outer_temp_failure' and reservations>=3) or
                             (case=='inner_temp_failure' and reservations==4)) else TMP[reservations]
                reservations+=1
            elif name in ('BN_CTX_start','BN_CTX_end'):
                m.check(m.reg('x0')==CTX)
                depth += 1 if name=='BN_CTX_start' else -1
                if not 0<=depth<=2:raise ValueError('unbalanced context nesting')
                result=0
            elif name=='BN_CTX_free':
                m.check(m.reg('x0')==0);result=0
            elif name in ('ERR_new','ERR_set_debug','ERR_set_error'):
                result=0
            else:raise ValueError(f'unexpected external helper {pc:#x} at {lr:#x}')
            m.skip(lr,result)
        else:
            m.step(pc)
            nxt=m.t.getConcreteRegisterValue(m.t.registers.pc)
            if m.reg('pc').isSymbolized():m.check(m.reg('pc')==nxt)
    if depth!=0 or 0x3cbca4 not in m.visited:raise ValueError('incomplete callback path')
    if success:m.check(*(m.reg(f'x{i}')==v for i,v in enumerate((REDUCED,OUT,ORDER,CTX))))
    if any(a.evaluate()<=POINT+24<a.evaluate()+n for a,n in m.reads):
        raise Counterexample('x-only conversion read the y member')
    expected={ 'unit_z':['BN_from_montgomery','BN_from_montgomery'],
              'general_z':['BN_from_montgomery','BN_set_word','BN_sub','BN_mod_exp_mont','BN_mod_sqr','BN_mod_mul_montgomery']}
    if success and [tag.split()[1] for tag in transfers]!=expected['unit_z' if unit else 'general_z']:
        raise ValueError('incomplete scalar transfer')
    return dict(instructions=m.steps,return_value=int(success),arithmetic_calls=transfers,
                callback_cut=hex(expected_end),temporary_gets=reservations)
