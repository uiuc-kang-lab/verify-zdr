"""Translate the linked callback's scalar and point expression to a HOL equation."""
from equation import equation, verify_path
from scalars import routines
from dispatch import selected, static_bindings


def hol(term):
    if isinstance(term, str):
        return {'G': 'G', 'Q': 'Q', 'n': 'n_384', 'r': 'r', 's': 's', 'digest': 'bs'}[term]
    op, *args = term
    xs = list(map(hol, args))
    if op == 'be48':
        return f'(native_digest_be {xs[0]})'
    if op == 'inv':
        return f'(inverse_mod {xs[1]} {xs[0]})'
    if op == 'mulmod':
        return f'(({xs[0]} * {xs[1]}) MOD {xs[2]})'
    if op == 'mul':
        return f'(group_pow E {xs[1]} {xs[0]})'
    if op == 'add':
        return f'(group_mul E {xs[0]} {xs[1]})'
    raise ValueError('unexpected proof term ' + op)


def execute(elf):
    data, _, image = selected(elf)
    static_bindings(data, image)
    images = routines(data)
    paths = equation(images)
    output, calls, compared = verify_path(images, cmp_result=0)
    reduced, reference = compared
    op, x_expression, modulus = reduced
    affine, point = x_expression
    if (op, affine, modulus, reference, output) != ('mod', 'affine_x', 'n', 'r', 1):
        raise ValueError('unexpected comparison')
    mismatch, _, _ = verify_path(images, cmp_result=-1)
    invalid, _, unused = verify_path(images, in_range=False)
    infinity, failed, unused_affine = verify_path(images, failed='EC_POINT_get_affine_coordinates')
    if (mismatch, invalid, unused, infinity, unused_affine) != (0, 0, None, -1, None) or 'BN_nnmod' in failed:
        raise ValueError('unexpected non-accepting status')
    program = hol(point)
    article = f'''let native_linked_callback = new_definition
 `native_linked_callback E G Q bs rb sb =
    let r = native_digest_be rb and s = native_digest_be sb in
    if ~(0 < r /\\ r < n_384 /\\ 0 < s /\\ s < n_384) then &{invalid}:int
    else native_affine_compare r {program}`;;
let LINKED_CALLBACK_IS_EQUATION = prove
 (`!E G Q bs rb sb. native_linked_callback E G Q bs rb sb = native_equation_status E G Q bs rb sb`,
  REWRITE_TAC[native_linked_callback;native_equation_status;native_two_scalar;LET_DEF;LET_END_DEF]);;
'''
    return dict(callback=hex(images['ossl_ecdsa_simple_verify_sig'][0]), paths=paths, root=compared,
                equality=output, inequality=mismatch, invalid_scalars=invalid, infinity=infinity,
                ordinary_schedule=calls), article
