"""Construct actual V2 raw replies from the enrolled issuer and its successfully written offer."""
from pathlib import Path

import check_socket_origin as origin

HERE = Path(__file__).resolve().parent
KEY = HERE / 'scoped_offer_key.rs.in'
REPLIES = HERE / 'issuer_replies.rs'
VECTORS = HERE / 'issuer_replies_vectors.rs.in'
INPUTS = (Path(__file__), KEY, REPLIES, VECTORS)
EXPECTED = 'Both typed protected replies flushed their measured flight without releasing a worker'
CONTROLS = (
    ('reply_use_different_offer_key', 'confined_boundary', 'effects.rs', 'effects::measured_prelude::owned', 'SourceOffered::public_key',
     '        decoded.key\n', '        [0u8;32]\n'),
    ('reply_advance_wrong_context', 'issued_outputs', REPLIES.name, 'issuer_mailbox::issuer_replies', 'Mail::context_reply',
     'let next=Cursor::NextResponder(ctx as u128+1)', 'let next=Cursor::NextResponder(ctx as u128)'),
    ('reply_echo_wrong_challenge', 'issued_outputs', REPLIES.name, 'issuer_mailbox::issuer_replies', 'Mail::context_reply',
     'Issued::Ready(frame(&ch),frame(&body))', 'Issued::Ready(frame(&body),frame(&body))'),
    ('reply_replace_generated_flight', 'issued_outputs', REPLIES.name, 'issuer_mailbox::issuer_replies', 'SecondReply::finish',
     'Reply::Second(packet(&self.second),status)', 'Reply::Second(packet(&self.first),status)'),
    ('reply_exchange_external_key_directions', 'issued_outputs', REPLIES.name, 'issuer_mailbox::issuer_replies', 'SecondReply::finish',
     'Reply::Second(packet(&self.second),status)', 'Reply::Second(packet(&self.second),match status{Status::Ok=>Status::Ok,Status::Leak(rx,tx)=>Status::Leak(tx,rx)})'),
    ('reply_report_different_source_key', 'issued_outputs', REPLIES.name, 'issuer_mailbox::issuer_replies', 'Mail::peer_reply',
     'let key=offered.public_key();', 'let key=[0u8;32];'),
)

DELTAS = {'confined_boundary': 1, 'issued_outputs': 6}


def attach(entries):
    origin.stage.certified.add(entries['confined_boundary'][0].with_name('effects.rs'),
                               'pub open spec fn assigned_packet<', KEY.read_text())
    shared = entries['issued_outputs'][0].with_name('issuer_mailbox.rs')
    anchor = 'use crate::issuer_submission::{admit_context,admit_responder};'
    shared.write_text(origin.joined.once(shared.read_text(), anchor, '#[path="issuer_replies.rs"]\npub mod issuer_replies;\n'+anchor))
    target = shared.with_name(REPLIES.name)
    if target.exists():
        raise ValueError('duplicate issuer reply module')
    target.write_text(REPLIES.read_text())


def attach_native(entries):
    # The slot-store and ticket stages may also modify this file outside the exchange method.
    for name in origin.stage.APPS:
        path = entries[name][0].with_name('live_mailbox.rs')
        code = path.read_text()
        start = '            (Input::Context, _, _) => {'
        end = '            _ => None,'
        if code.count(start) != 1 or code.count(end) != 1:
            raise ValueError('different live mailbox reply cases')
        previous = code[code.index(start):code.index(end)]
        for field in ('context(raw)?', 'Issued::Ready', 'peer(raw)?', 'self.keys.remove(&ctx)?', 'Reply::Second'):
            if previous.count(field) != 1:
                raise ValueError('different live raw reply '+field)
        code = origin.joined.once(code,previous,'''            (Input::Context, _, _) => self.link.borrow_mut().context_reply(raw),
            (Input::ResponderFlight, _, _) => {
                let pending = self.link.borrow_mut().peer_reply(raw)?;
                let (ctx, key, first, second) = pending.arguments();
                let status = self.release.external(ctx, key, first, second);
                Some(pending.finish(status))
            }
''')
        for original,new in [('issuer_mailbox::Mail, Issued, Packet, Reply, Setup','issuer_mailbox::Mail, Reply, Setup'),
                             ('cell::RefCell, collections::BTreeMap, rc::Rc','cell::RefCell, rc::Rc'),
                             ('    keys: BTreeMap<usize, [u8; 32]>,\n',''),
                             ('        keys: BTreeMap::new(),\n','')]:
            code=origin.joined.once(code,original,new)
        path.write_text(code)


def fixture(source):
    cases = VECTORS.read_text()
    fixed = cases.replace("APP_CRATE", origin.stage.APPS[0]).replace("/*prediction*/", "")
    predicted = cases.replace("APP_CRATE", origin.stage.APPS[1]).replace("/*prediction*/", "Prediction{request_body:3,response_body:3},")
    source = origin.joined.once(source, 'mod predicted {', fixed + '\nmod predicted {')
    anchor = 'use committed_application::socket_prediction::Prediction;'
    source = origin.joined.once(source, anchor, anchor + '\n' + predicted)
    anchor = '    live_mailbox_cases(&d,&model);'
    return origin.joined.once(source, anchor, '    protected_issuer_reply(&d,&model);\n    predicted::protected_issuer_reply(&d,&model);\n' + f'    println!("{EXPECTED}");\n' + anchor)
