"""Keep both native calls and the original second-mix proofs; expose their existing transport metadata."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
MIX = PROOF / 'padded-second-mix/second_mix.rs'
TICKETS = PROOF / 'padded-exponent-sampling/tickets.rs'
SAMPLED = PROOF / 'padded-sampled-handshake/sampled.rs'
DELAYED = PROOF / 'padded-delayed-request/delayed.rs'


def wrappers():
    source = MIX.read_text()
    parts = []
    for name, end, role, transcript, session in [
        ('initiator', 'pub open spec fn produced', 'Client', 'seq![i.first(),second@]', 'i.session()'),
        ('responder', '\n}\n}', 'Server', 'seq![first@,final(second)@]', 'r.session()'),
    ]:
        begin = source.index(f'pub fn {name}<')
        stop = source.index(end, begin)
        original = source[begin:stop + (2 if name == 'responder' else 0)]
        anchor = '    ensures out matches Some(c) ==> '
        if original.count(anchor) != 1:
            raise ValueError(name)
        rhs = f'c.session()=={session} && c.endpoint()==Endpoint::{role} && c.transcript()=={transcript}'
        if name == 'initiator':
            premise = 'input.len()==32 && P::dh_model(i.ephemeral(),second@.take(32))==Some(input)'
            requires = '    requires input.len()==32,P::dh_model(i.ephemeral(),second@.take(32))==Some(input),\n'
            if original.count(requires) != 1 or original.count('if out.is_some()') != 1:
                raise ValueError('changed initiator proof')
            original = original.replace(requires, '').replace('if out.is_some()', f'if out.is_some() && {premise}')
            original = original.replace(anchor, anchor + premise + ' ==> ')
        parts.append(original.replace(anchor, f'    ensures out matches Some(c) ==> {rhs},\n        out matches Some(c) ==> '))
    return ('use vstd::prelude::*;\nuse confined_boundary::{handshake::Endpoint,composition::Transport};\n'
            'use roster::{noise,reduction as h,second_mix::{produced,client_keys,reached,derive,mac}};\n'
            'verus! {\n' + '\n'.join(parts) + '\n}\n')


def stage(work):
    sources = [DELAYED, TICKETS, SAMPLED, HERE / 'keys.rs', HERE / 'raw.rs']
    for file in sources:
        shutil.copyfile(file, work / file.name)
    native = work / 'native.rs'
    native.write_text(wrappers())
    lib = work / 'lib.rs'
    lib.write_text('pub use roster::{continuation,duplex,experiment,finite,first,noise,odh_traffic,probability,'
                   'reduction,second_mix,split_law,traffic_keys};\n'
                   'pub mod delayed; pub mod native; pub mod keys; pub mod tickets; pub mod sampled; pub mod raw;\n')
    return lib, sources + [MIX, HERE / 'stage.py']
