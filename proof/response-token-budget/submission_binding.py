"""Expose the authenticated publication facts to the consecutive CLI submission proof."""
from continuity import replace_once


def strengthen(path):
    text = path.read_text()
    marker = '            &&& order.cut().is_prefix_of(final(app).log())'
    text = replace_once(text, marker, marker + '''
            &&& late::authenticated(*old(app),socket,order.ep())
            &&& order.cut()==final(app).log() && old(app).log().is_prefix_of(order.cut())
            &&& order.cut().len()==old(app).log().len()+1
            &&& old(app).hub().slots()[socket as int].binding().finish_at==Some(order.finish())
            &&& order.approval()==old(app).hub().clients().approvals()[order.ep().attempt as int].accepted
            &&& old(app).raw().is_prefix_of(final(app).raw()) && final(app).raw().len()==old(app).raw().len()+1
            &&& final(app).raw().last().0.port==query_driver::Input::InitiatorSend
            &&& final(app).raw().last().0.address==issued_inputs::replica(order.cut().last().0)
            &&& final(app).raw().last().0.value==issued_inputs::tuple(order.cut().last().1)''')
    conditional = '                &&& late::authenticated(*old(app),socket,order.ep()) ==> order.ep()==w.endpoint'
    text = replace_once(text, conditional, '                &&& order.ep()==w.endpoint')
    marker = '            assert(order.cut().is_prefix_of(app.log()));'
    text = replace_once(text, marker, marker + '''
            assert(late::authenticated(prompted,socket,order.ep()));
            assert(prompted.hub()==old(app).hub());
            assert(late::authenticated(*old(app),socket,order.ep()));''')
    path.write_text(text)
