"""Attach private delayed CLI admission to an already registered shared dispatcher."""
from pathlib import Path
import shutil

HERE=Path(__file__).resolve().parent
ARTICLE=HERE/'late_private_port.rs'
INPUTS=(Path(__file__),ARTICLE)

def once(s,before,after):
    if s.count(before)!=1:raise ValueError('different qualified source at '+before)
    return s.replace(before,after)

def attach_legacy(root):
    reg=root.with_name('private_ports.rs')
    anchor='&&& final(hub).view().at(k).request_limit()==mr'
    reg.write_text(once(reg.read_text(),anchor,anchor+' && final(hub).view().at(k).limit()==ms'))
    p=root.parent/'private_ports/ideal_port_events.rs'
    s=p.read_text();anchor='&&& s.joins(a,c,p.receiver().transcript()) && s.protected_context(a)==c'
    p.write_text(once(s,anchor,anchor+'''
                &&& p.limit()==ms && a<old(pool).rows().len() && (old(pool).rows()[a as int] matches Resident::Application(pair)
                    && pair.client()==p.receiver() && pair.server()==p.endpoint().crypto())'''))

def attach(root):
    p=root.with_name('borrowed_ideal_receipt.rs');s=p.read_text()
    anchor='&&& final(l).log().last().grant()==g && final(l).log().last() is Connect'
    old='old(l).valid(),old(pool).valid(),handler.ready(),\n    ensures final(l).valid(),final(pool).valid(),res matches'
    s=once(s,old,old.replace('res matches','res.is_none() ==> final(l).log()==old(l).log() && final(l).base().view()==old(l).base().view() && final(pool).rows()==old(pool).rows(),\n        res matches'))
    s=once(s,anchor,anchor+'''
        &&& late_private_port::old_origin(*old(l),*final(l),*old(pool),*final(pool),g,a,c,rq,wire)
        &&& p.account().limit()==rq && final(l).base().view().at(g.seat()).limit()==rs''')
    p.write_text(s+'\n#[path="late_private_port.rs"] pub mod late_private_port;\n')
    r=root.with_name('retry_private_port.rs');s=r.read_text();anchor="impl<'b> History<'b>{\n    /// Borrow"
    s=once(s,anchor,"""impl<'b> History<'b>{
    pub(super) fn from_accepted(row:Accepted<'b>)->(h:Self)
        requires row.valid(),ensures h.valid(row.account().grant(),row.id(),row.body()),h.pending()==Some(row),h.records().len()==0,
    {Self{pending:Some(row),records:Vec::new()}}
    /// Borrow""")
    r.write_text(once(s,'    fn poll<G:TrafficOracle','    pub(super) fn poll<G:TrafficOracle'))
    shutil.copyfile(ARTICLE,p.with_name(ARTICLE.name))

ADDED_BODIES=13
MOD='borrowed_ideal_receipt::late_private_port'
CONTROLS=tuple((label,ARTICLE.name,MOD,method,old,new) for label,method,old,new in (
    ('use_the_v2_socket_as_legacy_attempt','admit','super::connect(l,reg,pool,ep.attempt,ep.context,','super::connect(l,reg,pool,s,ep.context,'),
    ('retarget_the_installed_recipient_to_the_legacy_seat','admit','*p=Deferred{home:p.home,','*p=Deferred{home:w,'),
    ('use_a_different_private_request_id','admit','ep.context,handler,id,ep.request','ep.context,handler,[5u8;8],ep.request'),
    ('replace_the_approved_response_limit','admit','id,ep.request as usize,ep.response as usize','id,ep.request as usize,0'),
    ('read_the_prompt_before_authentication','prompt','else{return PromptResult::Waiting;};','else{let _early=source.finish();return PromptResult::Waiting;};'),
    ('submit_other_bytes_on_the_old_grant','submit_old','(*handle).submit(l,body)','(*handle).submit(l,Vec::new())'),
    ('terminate_the_v2_private_read_while_waiting','send','None=>return Outcome::Waiting,Some(Prompt::Stopped)','None=>return app.submit(s),Some(Prompt::Stopped)'),
))
