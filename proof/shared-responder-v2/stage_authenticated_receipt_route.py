"""Stage protected receipt-route sources on the mixed receipt graph."""
from pathlib import Path
import shutil
HERE=Path(__file__).resolve().parent
CRATE='authenticated_receipt_route'
LOWER=('approved_first','client_stream_io','client_stream','ideal_port_boundary','application_scheduler','owned_application','independent_private','mixed_receipt')
DELTAS={'approved_first':1,'client_stream_io':1,'client_stream':1,'owned_application':1,'ideal_port_boundary':1,'application_scheduler':1,CRATE:8}
FILES=('authenticated_receipt_route.rs', 'receipt_route_socket.rs.in','receipt_route_application.rs.in','receipt_route_ledger.rs.in')
import check_mixed_receipt as previous
CHANNEL=previous.previous.ROOT/'proof/noise-packets/checkpoint_port_channel.rs'
INPUTS=(Path(__file__),*(HERE/n for n in FILES),CHANNEL)
CASES=()

def once(s,a,b):
    if s.count(a)!=1:raise ValueError('different receipt route source: '+a)
    return s.replace(a,b)

def approvals(s):
    i=s.index('    pub fn approve(');j=s.index('\n    proof fn traffic_step',i);k=s.index('\n    {\n        let ghost pol=',i)
    header=s[i:k];impl=s[i:j]
    impl=once(impl,'pub fn approve(','pub fn approve_session(')
    impl=once(impl,'Ghost<Option<client::Approval>>))','Ghost<Option<client::Approval>>,Option<handshake::Session>))')
    impl=once(impl,'        ensures final(self).valid(),','''        ensures out.2==match out.1@{Some(a)=>Some(handshake::Session{key:a.key,binding:a.binding}),None=>None},
            final(self).valid(),''')
    impl=once(impl,'Admission::Rejected,Ghost(None))','Admission::Rejected,Ghost(None),None)')
    impl=once(impl,'let receipt=Ghost(Some(approval));','let receipt=Ghost(Some(approval));let session=Some(handshake::Session{key:approval.key,binding:approval.binding});')
    if impl.count(',receipt)')!=5:raise ValueError('different approval outcomes')
    impl=impl.replace(',receipt)',',receipt,session)')
    return s[:i]+impl+header+'''
    {
        let (result,receipt,_session)=self.approve_session(c,policy,nonce,body);
        (result,receipt)
    }
'''+s[j:]
def attach_lower(name,root):
    if name=='independent_private':
        p=root.with_name('independent_private_rounds.rs');s=p.read_text()
        p.write_text(once(s,'ensures out.3==out.2@.is_some(),','ensures final(origin).grant()==old(origin).grant() && final(origin).address()==old(origin).address(),out.3==out.2@.is_some(),'));return
    if name=='mixed_receipt':
        p=root.with_name('mixed_observer.rs');s=p.read_text()
        p.write_text(once(s,'ensures final(self).valid(),final(app).valid(),final(ledger).valid(),','ensures final(origin).grant()==old(origin).grant() && final(origin).address()==old(origin).address(),final(self).valid(),final(app).valid(),final(ledger).valid(),'));return
    if name=='ideal_port_boundary':
        p=root.with_name('noise_nk.rs');p.write_text(p.read_text()+'\n'+CHANNEL.read_text());return
    if name=='application_scheduler':
        p=root.parent/'private_ports'/'ideal_port_events.rs';p.write_text(p.read_text()+'\n'+(HERE/FILES[3]).read_text());return
    s=root.read_text()
    if name=='approved_first':s=approvals(s)
    elif name=='client_stream_io':
        s+='\nverus! { impl Stream { pub fn sent_first(&self)->(f:Flight) ensures f==self.view().first,{self.first} } }\n'
    elif name=='client_stream':
        s=once(s,'pub attempt:Option<usize>,pub caps:(u32,u32),','pub attempt:Option<usize>,pub caps:(u32,u32),pub session:Option<confined_boundary::handshake::Session>,')
        s=once(s,'&& b.caps==(ds[a as int].accepted.max_request,ds[a as int].accepted.max_response)','''&& b.caps==(ds[a as int].accepted.max_request,ds[a as int].accepted.max_response)
            && b.session==Some(confined_boundary::handshake::Session{key:ds[a as int].accepted.key,binding:ds[a as int].accepted.binding})''')
        s=once(s,'attempt:Option<usize>,caps:(u32,u32),','attempt:Option<usize>,caps:(u32,u32),session:Option<confined_boundary::handshake::Session>,')
        s=once(s,'caps:self.caps,offer:self.offer@','caps:self.caps,session:self.session,offer:self.offer@')
        s=once(s,'let decision=clients.approve(&mut self.checker,p,nonce,body).0;','let (decision,_receipt,checked)=clients.approve_session(&mut self.checker,p,nonce,body);')
        s=once(s,'self.caps=(confined_boundary::offer::read_word','self.session=checked;\n                    self.caps=(confined_boundary::offer::read_word')
        s=once(s,'attempt:None,caps:(0,0),','attempt:None,caps:(0,0),session:None,')
        s+='\n'+(HERE/FILES[1]).read_text()
    elif name=='owned_application':s+='\n'+(HERE/FILES[2]).read_text()
    else:raise ValueError(name)
    root.write_text(s)
def attach(work,nodes):
    for n in LOWER:attach_lower(n,nodes[n][0])
    root=work/CRATE/(CRATE+'.rs');root.parent.mkdir();shutil.copyfile(HERE/FILES[0],root)
    nodes[CRATE]=(root,(*nodes['mixed_receipt'][1],'mixed_receipt'))
