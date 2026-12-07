"""Select the actual release framing and the parent journal's proved header lemma."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def select(source, start, after):
    assert source.count(start) == 1 and source.count(after) == 1
    body = source[source.index(start):source.index(after)].rstrip()
    if not body.endswith('}'):
        raise ValueError('incomplete source fragment')
    return body


def article(root):
    offer = (root/'tee/boundary/src/offer.rs').read_text()
    effect = (root/'tee/boundary/src/effects.rs').read_text()
    journal = (root/'proof/client-session-frames/frames.rs').read_text()
    start = offer.index('pub open spec fn word(')
    end = offer.index('\n}', offer.index('pub fn write_word', start)) + 2
    words = offer[start:end]
    frame = select(effect, 'pub open spec fn frame(', 'pub open spec fn framed<')
    first = select(journal, 'pub proof fn first_u32(', 'pub proof fn offer_projection')
    frames = journal[journal.index('pub enum Frame{'):journal.index('pub struct Journal<')].rstrip()
    limits = select(journal, 'pub open spec fn direction(', 'pub open spec fn wrapped<')
    src = (HERE/'wire.rs').read_text()
    for marker, original in [('WORDS', words), ('FRAME', frame), ('FIRST_U32', first), ('FRAME_TYPE', frames), ('LIMITS', limits)]:
        target = f'// SOURCE_{marker}\n'
        assert src.count(target) == 1
        src = src.replace(target, original+'\n')
    return src
