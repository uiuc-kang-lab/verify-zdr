"""Reuse the checked pre-existing scheduling-observation registry for a local poll handoff."""
from pathlib import Path
import hashlib
HERE=Path(__file__).resolve().parent
REGISTRY=HERE.parent/'noise-packets'/'poll_observations.rs'
INPUTS=(Path(__file__),HERE/'handoff_poll.rs',HERE/'selected_cancelled.rs.in',HERE/'class_only.rs.in',REGISTRY)
DELTAS={'owned_application':27,'committed_application':27}

def attach(root,committed=False,registry=None):
    if root.with_name('handoff_poll.rs').exists(): raise ValueError('duplicate poll handoff')
    raw=(registry or REGISTRY).read_bytes()
    if hashlib.sha256(raw).hexdigest()!='fca7c39cd2db08b0a094a2f248e02f1202c1fee6a7ea5bbc171276d764de9638':
        raise ValueError('different certified poll-observer input')
    src=raw.decode()
    begin=src.index('/// The public demultiplexer buffers')
    final=src.index('#[cfg(not(verus_keep_ghost))]')
    board=src[:begin].replace('use super::NextPoll;','')+'''
impl Token<'_>{pub(crate) fn stamp(&self)->(s:Stamp) ensures s==self.view(),{self.stamp}}
impl Book<'_>{
    pub(crate) fn unused(&self,context:usize,worker:usize)->(r:bool)
        ensures r==(forall|i:int| 0<=i<self.rows().len() ==> {let k=(#[trigger] self.rows()[i]).key();
            k.context!=context && k.worker!=worker}),
    {
        let mut i=0;
        while i<self.rows.len()
            invariant i<=self.rows.len(),forall|j:int| 0<=j<i ==> {let k=(#[trigger] self.rows()[j]).key();k.context!=context && k.worker!=worker},
            decreases self.rows.len()-i,
        {let k=self.rows[i].key;
            if k.context==context || k.worker==worker{
                assert(self.rows()[i as int].key()==k);
                return false;
            }i+=1;}
        true
    }
}
}
'''+src[final:]
    board=board.replace("impl Token<'_>{pub(crate)", (HERE/'class_only.rs.in').read_text()+"\nimpl Token<'_>{pub(crate)",1)
    root.with_name('registered_poll.rs').write_text(board)
    data=(HERE/'handoff_poll.rs').read_text()
    if committed:data=data.replace('use crate::causal_sizing::PublicSizing;', 'use owned_application::causal_sizing::PublicSizing;')
    root.with_name('handoff_poll.rs').write_text(data)
    with root.with_name('selected_producer.rs').open('a') as f:f.write('\n'+(HERE/'selected_cancelled.rs.in').read_text())
    with root.open('a') as f:f.write('\npub mod registered_poll;\npub mod handoff_poll;\n')
