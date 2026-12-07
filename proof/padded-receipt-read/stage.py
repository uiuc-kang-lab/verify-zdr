"""Add specifications and ghost reasoning to the previously qualified receipt and service."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('changed proof insertion site: ' + before)
    return source.replace(before, after)


def strengthen(src):
    path = src / 'receipt.rs'
    text = path.read_text()
    anchor = 'pub fn confirm<I:Io,D:Hash>'
    text = replace_once(text, anchor, (HERE / 'observation.rs').read_text() + '\n' + anchor)
    anchor = '        ok ==> final(io).received()'
    text = replace_once(text, anchor, '        observation(old(io).received(),final(io).received(),D::digest(wire@.skip(4))@,ok),\n' + anchor)
    anchor = 'let n=match effects::read_frame(io,&mut received,32)'
    text = replace_once(text, anchor, '''let result=effects::read_frame(io,&mut received,32);
    proof {observe(old(io).received(),io.received(),D::digest(wire@.skip(4))@,result,received@);}
    let n=match result''')
    path.write_text(text)
    for name, label, start in [('confirmed', 'Result::ReceiptRejected', 'old(io).received()'),
                                ('issued', 'confirmed::Result::ReceiptRejected', 'inbound')]:
        path = src / (name + '.rs')
        text = path.read_text()
        anchor = label + '=>final(io).observed()==old(io).observed()+final(wire)@,'
        text = replace_once(text, anchor, anchor[:-1] + '\n                && crate::receipt::observation(' + start +
                            ',final(io).received(),D::digest(final(wire)@.skip(4))@,false),')
        path.write_text(text)
