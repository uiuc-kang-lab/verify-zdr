"""Exercise registered reader delivery with actual physical writes in both application dispatchers."""
from pathlib import Path

import check_classified_dispatch as parent

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / 'peer_delivery_vectors.rs.in'
INPUTS = (Path(__file__), TEMPLATE, parent.callback.CASES)
EXPECTED = 'Both registered peers authenticated independent physical deliveries across every second-frame cut and retained full bytes after server failure'
once = parent.previous.joined.once

def source(app, prediction):
    single = parent.callback.CASES.read_text()
    single = once(single,'pub fn protected_issuer_reply(', 'pub fn single_run_peer_delivery(')
    single = once(single,'|_seat, peer, bytes|','|seat, peer, bytes|')
    single = once(single,'owned::begin(peer.into_peer(), o.key, binding, &mut first)','owned::begin_external(seat, peer, o.key, binding, &mut first)')
    single = once(single,'assert!(owned::register(other, flight, *b"hidden-1", b"private").is_some());','''let mut reader=issued_outputs::registered_peer_reader::PeerReader::new(other);
                    assert_eq!(reader.context(),0);
                    for fragment in [0..2,2..4,4..23,23..52] {
                        assert!(reader.complete(0).is_none());
                        assert!(reader.receive(0,application_frame::Transfer::Progress(&second.bytes[fragment])));
                    }
                    let (_,_,registered)=reader.complete(0).unwrap();
                    assert!(registered.ticket(*b"hidden-1",b"private").is_some());
                    assert!(reader.complete(0).is_none());''')
    return (single + '\n' + TEMPLATE.read_text()).replace('APP_CRATE',app).replace('/*prediction*/',prediction)

def fixture(text):
    for app, prediction in zip(parent.callback.APPS,('', 'Prediction{request_body:3,response_body:3},')):
        proto = parent.callback.CASES.read_text().replace('APP_CRATE',app).replace('/*prediction*/',prediction)
        text = once(text,proto,proto+'\n'+source(app,prediction))
    anchor='    predicted::protected_issuer_reply(&d,&model);'
    return once(text,anchor,anchor+'''
    single_run_peer_delivery(&d,&model);
    predicted::single_run_peer_delivery(&d,&model);
    peer_delivery_test::run(&d,&model);
    predicted::peer_delivery_test::run(&d,&model);
    println!("'''+EXPECTED+'''");''')
