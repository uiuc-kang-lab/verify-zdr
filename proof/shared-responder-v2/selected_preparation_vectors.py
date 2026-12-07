"""Exercise a real admitted refusal followed by a repeated first on the same still-occupied epoch."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'selected_preparation_vectors.rs.in'
INPUTS = (Path(__file__), SOURCE)
EXPECTED = 'The spent responder lane refused a retry before another model hash or raw submission'


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError('different selected-model fixture')
    return source.replace(old, new)


def fixture(source):
    marker = 'impl ClientOps for Check {'
    start = source.index(marker)
    end = source.index('    fn verify_evidence', start)
    prefix = once(source[start:end], 'fn sha256(b:&[u8])->[u8;32]{', '''fn sha256(b:&[u8])->[u8;32]{
        if b.len()==1_192_099_840 { MODEL_HASH_CALLS.with(|n| n.set(n.get()+1)); }
        ''')
    source = source[:start] + '''thread_local! {
        static MODEL_HASH_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }
''' + prefix + source[end:]
    marker = '    pub(crate) fn selected_records('
    source = once(source, marker, SOURCE.read_text() + '\n' + marker)
    marker = '        let mut measured_storage = ModelBuffers::new();'
    return once(source, marker, marker + '\n        for short_cache in [false,true] { retry_after_refusal(public,d,limits,&mut local_storage,short_cache); }' +
                '\n        println!("' + EXPECTED + '");')
