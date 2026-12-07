"""Install the returned TCP-send projection and expose the gate on the original private poll."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
INPUTS = (Path(__file__), HERE / 'receipt_tcp_projection.rs')
BODIES = 12

def route(root):
    code = root.read_text()
    line = 'pub mod receipt_tcp_projection;'
    if line in code:
        raise ValueError('TCP projection already installed')
    old = root.with_name('original_recipient.rs')
    source = old.read_text()
    needle = '                &&& g.is_some() && out.2@.1.observed'
    extra = '''                &&& !want_wire ==> old(ledger).base().matches(g.unwrap())
                    && old(ledger).base().view().at(g.unwrap().seat()).released()
                    && old(ledger).base().view().at(g.unwrap().seat()).pending()==Some(r)
'''
    if source.count(needle) != 1:
        raise ValueError('original returned private result changed')
    old.write_text(source.replace(needle,extra+needle))
    shutil.copyfile(INPUTS[1],root.with_name('receipt_tcp_projection.rs'))
    root.write_text(code+'\n'+line+'\n')
