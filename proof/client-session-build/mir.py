"""Compare selected compiler-printed Rust MIR bodies. Keep all executable basic blocks."""
import hashlib
import re

# Grant only the printer differences caused by source coordinates and by
# rustc fully qualifying previously unique free names in the enlarged crate.
SPAN = re.compile(r'((?:<impl at |\{closure@)boundary/src/[A-Za-z_]+\.rs):\d+:\d+: \d+:\d+')
FREE = {
    'effects': ('read_frame', 'write_frame', 'emit', 'connect', 'request'),
    'client': ('approve',),
    'nitro_client': ('verify_claims', 'verify_claims_at'),
    'stdout': ('authorize',),
    'stream': ('read_exact', 'write_all'),
    'offer': ('read_word', 'write_word'),
}
METHODS = {
    'stream': ('new', 'read_exact', 'write_all', 'flush'),
    'nitro_client': ('verify_evidence', 'sha256', 'build_initiator'),
    'client': ('finish', 'request'),
    'stdout': ('write_to',),
}


def get_functions(text):
    found = {}
    for match in re.finditer(r'^fn ([^\n(]+)(\([^\n]+\{\n)(.*?)^}\n', text, re.M | re.S):
        name, args, code = match.groups()
        if '{closure' in name:
            continue
        label = None
        for module, names in FREE.items():
            for function in names:
                if name in (function, module + '::' + function):
                    label = module + '::' + function
                    break
        for module, methods in METHODS.items():
            if not name.startswith(module + '::<impl at boundary/src/' + module + '.rs:'):
                continue
            method = name.rsplit('::', 1)[-1]
            if method in methods:
                if module == 'client':
                    receiver = re.match(r'\(_1: (?:client::)?(Accepted|Established|Awaiting)<', args)
                    if not receiver:
                        raise ValueError('unknown client receiver ' + name)
                    label = 'client::' + receiver[1] + '::' + method
                else:
                    label = module + '::impl::' + method
        if label is None:
            continue
        if label in found:
            raise ValueError('ambiguous function ' + label)
        pos = code.index('    bb0:')
        header, blocks = code[:pos], code[pos:]
        # Locals have unique numbers; moving their debug scope or toggling the
        # source-level mutable binding does not alter MIR's typed locals. Keep
        # all local IDs/types and every executable statement/terminator.
        locals_ = {}
        for local, typ in re.findall(r'^\s*let (?:mut )?_(\d+): (.+);$', header, re.M):
            if int(local) in locals_:
                raise ValueError('duplicate compiler local')
            locals_[int(local)] = typ
        typed = ''.join(f'_{idx}: {typ}\n' for idx, typ in sorted(locals_.items()))
        found[label] = SPAN.sub(r'\1', label + args + typed + blocks)
    return found


def digest(data):
    return hashlib.sha256(data.encode()).hexdigest()
