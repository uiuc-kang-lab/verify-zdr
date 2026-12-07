"""Reconstruct the V1 runner and byte observer from their selected sources."""
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
HEADER = 'proof/public-allocation-header/evidence.json'
TEST = 'proof/stopped-private-receipt-header/evidence.json'
SOURCE = 'proof/request-header-source-view/evidence.json'
HISTORY = 'proof/issued-execution-history/evidence.json'
PARENTS = {
    HEADER: '173c1022064d036987e2ee10614b260aff51fc30392e617b722a12bcc4f1dd6f',
    HISTORY: '664b5a7d2e85dd2b11b5fb7acb8cfd8ab55ee604a35448da67dfc31dfb1c27c9',
    SOURCE: 'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
    TEST: '9faba8a20802de0e4d635e6c6cad673567b3d7b8b28d3a58ebedfa228d0fa59d',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(root, work, modules):
    for path, pin in PARENTS.items():
        if sha(root/path) != pin:
            raise ValueError('changed parent ' + path)
    parent = json.loads((root / HEADER).read_bytes())
    sources = {
        'joint.rs': 'proof/ideal-attestation/joint_environment.rs',
        'joint_routing.rs': 'proof/ideal-attestation/joint_routing.rs',
        'finite_oracle.rs': 'tee/boundary/src/finite_oracle.rs',
        'offer.rs': 'tee/boundary/src/offer.rs',
        'stopped_reading.rs': 'proof/stopped-private-receipt-header/observer.rs',
        'stopped_tester.rs': 'proof/stopped-private-receipt-header/tester.rs',
    }
    # Apply the exact import relocations used by the selected parent. The
    # resulting complete module files must match its staged content hashes.
    staged = work / 'src'
    staged.mkdir(parents=True,exist_ok=True)
    for name, source in sources.items():
        text = (root / source).read_text()
        if name == 'joint.rs':
            text = text.replace('#[path = "../../tee/boundary/src/finite_oracle.rs"]\nmod finite_oracle;',
                                '#[path = "finite_oracle.rs"]\npub mod finite_oracle;')
            text = text.replace('pub mod joint_routing;', '#[path = "joint_routing.rs"] pub mod joint_routing;')
        if name == 'stopped_reading.rs':
            latch = text[text.index('pub open spec fn latch('):text.index('pub open spec fn directed')]
            reading = text[text.index('pub struct Reading'):text.index('// A single suffix')]
            text = ('use vstd::prelude::*;use crate::stopped_cuts::{third,pass};verus! {\n'
                    'pub type Bytes=Seq<u8>;pub type Guess=Option<Bytes>;\n' + latch + reading + '}\n')
        if name == 'stopped_tester.rs':
            text = text.replace('use crate::{cuts,observer::{self,Reading}};',
                'use crate::{stopped_cuts as cuts,stopped_reading as observer};use crate::stopped_reading::Reading;')
        (staged / name).write_text(text)
    original = (root / 'proof/request-header-source-view/cuts.rs').read_text()
    sections = [('pub open spec fn header(', 'pub open spec fn width('),
                ('pub proof fn header_value(', 'pub proof fn optimal(')]
    cuts = ''.join(original[original.index(a):original.index(b)] for a, b in sections)
    cuts += original[original.index('pub open spec fn third('):original.rindex('}')]
    (staged / 'stopped_cuts.rs').write_text('use vstd::prelude::*;use crate::offer;verus! {\n' + cuts + '}\n')
    for source in staged.glob('*.rs'):
        if source.name in {*sources, 'stopped_cuts.rs'} and sha(source) != parent['staged_sha256'][source.name]:
            raise ValueError('different V1 module ' + source.name)
    history = json.loads((root / HISTORY).read_bytes())
    portable = root/'proof/issued-execution-history/portable.rs'
    if sha(portable) != history['staged_sha256']['participant']['portable.rs']:
        raise ValueError('changed portable observer')
    types = [line for line in portable.read_text().splitlines() if line.startswith(('pub type Address=', 'pub type View='))]
    if len(types) != 2:
        raise ValueError('changed addressed public increment type')
    (staged/'word_shape.rs').write_text('use vstd::prelude::*;verus! {\n'+'\n'.join(types)+'\n}\n')
    for name in modules:
        shutil.copyfile(HERE/(name+'.rs'), staged/(name+'.rs'))
    names = ['word_shape', 'joint', 'offer', 'stopped_cuts', 'stopped_reading', 'stopped_tester', *modules]
    entry = staged / 'lib.rs'
    entry.write_text('extern crate alloc;\n'+''.join('pub mod '+n+';\n' for n in names))
    return entry
