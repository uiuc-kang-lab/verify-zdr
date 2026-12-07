"""Attach the public request-header rule to each independently scheduled responder."""
from pathlib import Path
HERE=Path(__file__).resolve().parent
INPUTS=tuple(HERE/p for p in ('stage_public_request_sizing.py','public_request_sizing.rs','selected_size.rs.in','selected_evidence.rs.in','response_sizing_submission.rs.in','committed_request_size.rs.in'))
DELTAS = {'owned_application': 11, 'committed_application': 11}

def attach(root,committed=False):
    n='public_request_sizing'
    if ('pub mod '+n+';') in root.read_text() or root.with_name(n+'.rs').exists():
        raise ValueError('request sizing policy already installed')
    wr=root.with_name('owned_records.rs')
    code=wr.read_text()
    anchor='    pub fn payload(&self)->'
    if code.count(anchor)!=1:raise ValueError('different request writer')
    start="""    pub(crate) fn starts_header(&self)->(yes:bool)
        ensures yes==(self.part()==Part::Header && self.cursor()==0),
    { matches!(self.part,Part::Header) && self.cursor==0 }
"""
    wr.write_text(code.replace(anchor,start+anchor))
    selected=root.with_name('selected_producer.rs')
    with selected.open('a') as f:f.write('\n'+(HERE/'selected_size.rs.in').read_text())
    data=(HERE/(n+'.rs')).read_text()
    if committed:data=data.replace('use crate::causal_sizing::PublicSizing;','use owned_application::causal_sizing::PublicSizing;')
    root.with_name(n+'.rs').write_text(data+'\n'+(HERE/'selected_evidence.rs.in').read_text())
    use_site='committed_request_size.rs.in' if committed else 'response_sizing_submission.rs.in'
    with root.with_name(n+'.rs').open('a') as f:f.write('\n'+(HERE/use_site).read_text())
    with root.open('a') as f:f.write('\npub mod '+n+';\n')
