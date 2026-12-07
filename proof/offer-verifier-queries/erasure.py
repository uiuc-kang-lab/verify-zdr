"""Erase only checked ghost code and the known forwarding shims from six copies."""
import hashlib
import re

COPIES = {
    'p384_signature': ('scalars.rs', ['verify']),
    'attestation_path': ('path.rs', ['verify_link', 'verify']),
    'attestation_acceptance': ('acceptance.rs', ['signing_digest', 'authenticate_signature', 'verify']),
}

# Only these calls can reach the P-384 primitive from the cloned entry.
# Checking the observed callee as well as the erased body also catches a call
# to the unobserved original, which would otherwise erase to the same source.
ROUTES = {
    ('p384_signature', 'verify'): {'p.verify_signature': 1},
    ('attestation_path', 'verify_link'): {'q::hash_input': 1, 'crate::p384_signature::verify_observed': 1},
    ('attestation_path', 'verify'): {'verify_link_observed': 2},
    ('attestation_acceptance', 'signing_digest'): {'q::hash_input': 1},
    ('attestation_acceptance', 'authenticate_signature'): {'signing_digest_observed': 1,
        'crate::p384_signature::verify_observed': 1},
    ('attestation_acceptance', 'verify'): {'path::verify_observed': 1, 'authenticate_signature_observed': 1},
}


def block_end(source, start):
    depth = 0
    for i in range(start, len(source)):
        depth += (source[i] == '{') - (source[i] == '}')
        if depth == 0:
            return i + 1
    raise ValueError('unclosed brace')


def body(source, name):
    heads = list(re.finditer(r'\bfn\s+' + name + r'\s*<', source))
    if len(heads) != 1:
        raise ValueError('expected a single function ' + name)
    start = source.index('\n{', heads[0].end()) + 1
    return source[start:block_end(source, start)]


def tokens(source):
    # Identifiers and compound operators remain distinct tokens.
    return re.findall(r'\w+|::|=>|->|==|!=|<=|>=|&&|\|\||\.\.|[^\s]', source)


def replace_tokens(stream, pattern, replacement):
    a, b = tokens(pattern), tokens(replacement)
    i = 0
    while i <= len(stream) - len(a):
        if stream[i:i+len(a)] == a:
            stream[i:i+len(a)] = b
            i += len(b)
        else:
            i += 1


def erase(source, instrumented=False):
    # Verus independently enforces these blocks and variables are ghost.
    while m := re.search(r'\bproof\s*\{', source):
        source = source[:m.start()] + source[block_end(source, m.end()-1):]
    source = re.sub(r'\blet ghost \w+\s*=\s*[^;{}]+;', '', source)
    source = re.sub(r'\blet mut \w+:Ghost<Seq<(?:u8|path::Profile)>>=Ghost\(Seq::empty\(\)\);', '', source)
    source = re.sub(r'\binvariant\b[^{}]*?\bdecreases\b', 'decreases', source, flags=re.S)
    out = tokens(source)
    # The receiver and slice flow into hash_input's one production primitive call.
    if not instrumented:
        return out
    for raw, extra in [('&signed', 'raw'), ('&child[cp.certificate.tbs.start..cp.certificate.tbs.end]', '&mut raw')]:
        replace_tokens(out, f'q::hash_input(p,{raw},{extra})', f'p.hash384({raw})')
    # Only the identified ghost parameters may disappear. The ordinary arguments and
    # invocation count/order are checked by the equality of the entire erased body.
    for suffix in [',raw,Ghost(false),log)', ',raw,Ghost(true),log)', ',log,&mut used)', ',&mut raw)', ',log)']:
        replace_tokens(out, suffix, ')')
    for name in ['verify', 'verify_link', 'signing_digest', 'authenticate_signature']:
        replace_tokens(out, name + '_observed', name)
    replace_tokens(out, '{ let answer=p.verify_signature(point,digest,signature); answer }',
                   'p.verify_signature(point,digest,signature)')
    link = 'crate::p384_signature::verify(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature)'
    replace_tokens(out, 'let ok=' + link + '; ok', link)
    replace_tokens(out, 'Err(e)=>{return Err(Rejection::Path(e))}', 'Err(e)=>return Err(Rejection::Path(e))')
    return out


def route(text, module, name):
    for callee, count in ROUTES[module, name].items():
        if len(re.findall(r'(?<!\w)' + re.escape(callee) + r'\s*\(', text)) != count:
            raise ValueError(f'missing observed route {module}::{name} -> {callee}')


def check(here, source):
    result = {}
    for module, (extra, names) in COPIES.items():
        original = (source / (module + '.rs')).read_text()
        observed = (here / extra).read_text()
        for name in names:
            base = erase(body(original, name))
            watched = body(observed, name + '_observed')
            route(watched, module, name)
            clone = erase(watched, instrumented=True)
            if base != clone:
                raise ValueError(f'executable body differs for {module}::{name}\n{base}\n{clone}')
            result[module+'::'+name] = hashlib.sha256('\n'.join(base).encode()).hexdigest()
    hash_body = erase(body((here/'queries.rs').read_text(), 'hash_input'))
    if hash_body != tokens('{ p.hash384(bytes) }'):
        raise ValueError('different hash-input forwarding body')
    return result
