"""Propagate the concrete Noise reply reader's success through the approved client API."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'approved-issuer-transport'))
from stage import stage, once


def contract(text,fn,clauses):
    left,right=text.split('fn '+fn+'(',1)
    return left+'fn '+fn+'('+right.replace('ensures ','ensures '+clauses+',\n        ',1)


def prepare(source,work):
    stage(source,work)
    path=work/'composition.rs'
    s=once(path.read_text(),'    open spec fn exact_seal','    open spec fn reply_open(&self)->bool {false}\n    open spec fn exact_seal')
    s=contract(s,'open','''old(self).reply_open() && 16<=ciphertext.len()<=65535 && old(plaintext).len()==ciphertext.len()-16
            && old(self).incoming(ciphertext@).is_some() ==> result==Ok((ciphertext.len()-16) as usize)''')
    s=contract(s,'seal','old(self).reply_open() && result.is_ok() ==> final(self).reply_open()')
    before,after=s.split('pub fn send_request<T: Transport>',1)
    after=after.replace('ensures ','''ensures result.is_ok() && old(transport).reply_open() ==> final(transport).reply_open(),
        old(transport).exact_seal() && maximum<=61440 && body.len()<=maximum &&
        old(record).len()==9+body.len() && old(ciphertext).len()==25+body.len() ==> result.is_ok(),
        ''',1)
    before2,after2=after.split('pub fn receive_response<T: Transport>',1)
    after2=after2.replace('ensures ','''ensures old(transport).reply_open() && maximum<=61440 && 26<=ciphertext.len()<=maximum+26 &&
        old(plaintext).len()==ciphertext.len()-16 && (old(transport).incoming(ciphertext@) matches Some(p)
            && records::response_valid(p,id@,maximum)) ==> result.is_ok(),
        ''',1)
    path.write_text(before+'pub fn send_request<T: Transport>'+before2+'pub fn receive_response<T: Transport>'+after2)
    path=work/'noise_nk.rs'
    path.write_text(once(path.read_text(),'    open spec fn exact_seal','    open spec fn reply_open(&self)->bool {!self.failed() && !self.receive_used()}\n    open spec fn exact_seal'))
    path=work/'client.rs'
    s=contract(path.read_text(),'request','''self.transport().exact_seal() && body.len()<=self.approval().max_request
            && old(record).len()==9+body.len() && old(ciphertext).len()==25+body.len() ==> result.is_ok(),
        result matches Ok((a,_)) ==> (self.transport().reply_open() ==> a.transport().reply_open())
            && (self.transport().independent_receiver() ==> forall|ct:Seq<u8>| #[trigger] a.transport().incoming(ct)==self.transport().incoming(ct))''')
    before,after=s.split('impl<T:Transport> Awaiting<T>',1)
    path.write_text(before+'impl<T:Transport> Awaiting<T>'+contract(after,'finish','''self.transport().reply_open() &&
        26<=ciphertext.len()<=self.approval().max_response+26 && old(plaintext).len()==ciphertext.len()-16
        && (self.transport().incoming(ciphertext@) matches Some(p) && records::response_valid(p,self.request_id(),self.approval().max_response as usize))
        ==> result.is_ok()'''))
    path=work/'exchange.rs'
    path.write_text(once(path.read_text(),'Some(pair) ==> pair.linked()','Some(pair) ==> pair.usable() && pair.linked()')+(HERE/'application.rs.in').read_text())
