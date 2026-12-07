"""Stage the registered boundary with stronger ghost provenance at client completion."""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = 'records policy offer composition preimage client handshake server freshness noise_nk'.split()


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError('ambiguous qualification anchor ' + old)
    return source.replace(old, new)


def stage(source, work):
    pins = json.loads((HERE / 'registered-inputs.json').read_text())
    work.mkdir(parents=True, exist_ok=True)
    for name in ['lib', *MODULES]:
        filename = name + '.rs'
        raw = (source / filename).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins[filename]:
            raise ValueError('different registered source ' + filename)
        code = raw.decode()
        if name == 'lib':
            prefix, body = code.split('pub mod records;', 1)
            body = body.split('verus! {', 1)[1].split('#[cfg(any(feature = "client-io"', 1)[0]
            code = prefix + ''.join('pub mod ' + m + ';\n' for m in [*MODULES, 'exchange', 'issued', 'source_transport_handoff']) + 'verus! {' + body
        if name == 'noise_nk':
            code = once(code, 'enum Stage<P:Primitives>', (HERE / 'keys.rs.in').read_text() + 'enum Stage<P:Primitives>')
            code = once(code, '|| issued_split(c)) }', '|| issued_split(c)) && (c.endpoint()!=Endpoint::Client || client_split(c)) }')
            code = once(code, '&& i.session()==self.session {1}', '&& i.session()==self.session && from_initiate(i) {1}')
            anchor = 'assert(prior.accepts(message@));\n                    assert(c.transcript() =~= prior.transcript().push(message@));'
            code = once(code, anchor, anchor + '\n                    assert(client_split_witness(c,i,ck,h));\n                    assert(client_split(c));')
            code = once(code, 'ensures (result is Ok)==(!old(self).send_used()', 'ensures result is Ok ==> !final(self).failed(), (result is Ok)==(!old(self).send_used()')
            code += """
verus! {
impl<P:Primitives> Channel<P> {
    pub proof fn handoff_counters(&self)
        ensures self.send_counter()==if self.send_used() {1u64} else {0},
                self.receive_counter()==if self.receive_used() {1u64} else {0},
    {}
}
}
"""
        if name == 'handshake':
            code = once(code, 'Some(t) => t.session() == state.session()', 'Some(t) => H::unused_transport(t) && t.session() == state.session()')
        if name == 'client':
            code = once(code, 'Some(c) => c.valid() && c.approval()==self.approval()', 'Some(c) => H::unused_transport(c.transport()) && c.valid() && c.approval()==self.approval()')
            code = once(code, 'ensures approval_matches::<P>(expected,encoded,nonce,result.approval()),', 'ensures result.first()==first, approval_matches::<P>(expected,encoded,nonce,result.approval()),')
        (work / filename).write_text(code)
    # Keep the existing packet phase machine, starting from the already-owned channels.
    original = (HERE.parent / 'noise-packets/source_transport_handoff.rs').read_text()
    prefix = original.split('// Re-orient one real write_relation', 1)[0].replace('noise_encoding, ', '')
    phases = original[original.index('#[derive(Clone, Copy, PartialEq, Eq, Debug)]'):]
    (work / 'source_transport_handoff.rs').write_text(prefix + (HERE / 'traffic.rs.in').read_text() + phases)
    for name in ('exchange.rs', 'issued.rs'):
        (work / name).write_bytes((HERE / name).read_bytes())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src', type=Path)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    stage(args.registered_src, args.work)
