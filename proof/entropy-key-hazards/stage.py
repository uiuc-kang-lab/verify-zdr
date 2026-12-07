"""Copy only the original finite X25519 quotient arithmetic into a fresh verifier crate."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
QUOTIENT = 'tee/boundary/src/public_key_sampling.rs'


def quotient(root):
    s = (root / QUOTIENT).read_text()
    def cut(begin, end):
        if s.count(begin) != 1 or s.count(end) != 1:
            raise ValueError('changed original quotient boundary')
        return s[s.index(begin):s.index(end)]
    return ('use vstd::prelude::*;\nuse vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;\nverus! {\n'
            + cut('pub open spec fn alphabet()', 'pub open spec fn middle_radix()')
            + cut('pub open spec fn same_quotient(', '/// An explicit curve premise')
            + cut('pub proof fn classify(', 'pub open spec fn aliases()') + '}\n')


def stage(root, work):
    work.mkdir(exist_ok=True)
    (work / 'quotient.rs').write_text(quotient(root))
    shutil.copy(root/'proof/client-ctr-device-fallback/accounting.rs',work/'pool.rs')
    names = ['aliases', 'accounting', 'frontier', 'observation', 'public_price']
    for name in names:
        shutil.copy(HERE/(name+'.rs'),work/(name+'.rs'))
    entry = work / 'lib.rs'
    entry.write_text('pub mod quotient; pub mod pool; pub mod aliases; pub mod accounting; pub mod frontier; pub mod observation; pub mod public_price;\n')
    return entry
