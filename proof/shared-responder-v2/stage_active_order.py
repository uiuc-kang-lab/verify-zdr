"""Maintain the active order's socket, approval and two handshake positions through every application step."""
from pathlib import Path

HERE = Path(__file__).resolve().parent

def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError("different authenticated application at " + a)
    return s.replace(a,b)

def application(root):
    path = root.with_name('application_steps.rs.in')
    s=path.read_text()
    s=once(s,'    pub open spec fn valid(&self)->bool {',(HERE/'active_order_handshake.rs.in').read_text()+'\n    pub open spec fn valid(&self)->bool {')
    key='w.order().socket()==i'
    if s.count(key)!=4: raise ValueError('different seat invariant cardinality')
    s=s.replace(key,'(w.order().socket()==i && self.order_bound(i,w.order()))')
    key='        requires old_state.valid(),self.external==old_state.external,'
    s=once(s,key,'''        requires old_state.hub().clients().approvals().is_prefix_of(self.hub().clients().approvals()),
            forall|i:int| 0<=i<old_state.hub().slots().len() && old_state.hub().slots()[i].view().phase==client_stream_io::Phase::Connected
                ==> #[trigger] self.hub().slots()[i].binding()==old_state.hub().slots()[i].binding(),
'''+key.replace('        requires ', '            '))
    s=once(s,'                assert forall|j:int| 0<=j<w.cut().len()', '''                let o=w.order();
                assert(old_state.order_bound(i,o));
                assert(client_stream::bound(old_state.hub().slots()[i].view(),old_state.hub().slots()[i].binding(),
                    old_state.hub().clients().approvals(),old_state.log()));
                assert(self.hub().slots()[i].binding()==old_state.hub().slots()[i].binding());
                assert(self.hub().clients().approvals()[o.ep().attempt as int]==old_state.hub().clients().approvals()[o.ep().attempt as int]);
                assert(self.order_bound(i,o));
                assert forall|j:int| 0<=j<w.cut().len()''')
    path.write_text(s)
