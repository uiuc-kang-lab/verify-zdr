"""Install framed reads on the same dispatcher that owns the application sockets."""
import shutil

import check_owned_application as parent
from stage_retained_wire import once

HERE = parent.HERE
RECEIPT = HERE / "owned-application-evidence.json"


def stage(work):
    receipt = parent.previous.parent.reg.receipt(RECEIPT, "e6884bf476d85de34f9f217623effa50f01695fa7423bdcc19d48bc1cdb9519f")
    _, entries = parent.stage.stage(work)
    if {n:parent.base.sha(p) for n,(p,_) in entries.items()} != receipt["staged_source_sha256"]:
        raise ValueError("different owned application graph")
    for name, digest in receipt["staged_trees_sha256"].items():
        if parent.source_tree(entries[name][0].parent) != digest:
            raise ValueError("different owned application tree "+name)
    src = entries["owned_application"][0].parent
    for file in ("application_read.rs","application_input_steps.rs.in","application_read_origin.rs.in"):
        shutil.copyfile(HERE/file,src/file)
    add_reads(src)
    return receipt, entries


def add_reads(src):
    p=src/'owned_application.rs'
    s=once(p.read_text(),'pub mod owned_records;','pub mod owned_records;\npub mod application_read;')
    s=once(s,'order:Order, request_write:Write,','incoming:application_read::Reader, order:Order, request_write:Write,')
    s=once(s,'    pub closed spec fn request_write(&self)', '    pub closed spec fn reader(&self)->application_read::Reader{self.incoming}\n    pub closed spec fn request_write(&self)')
    s=once(s,'        &&& o.valid() && self.request_write()', '        &&& self.reader().valid() && self.reader().maximum()==61466\n        &&& o.valid() && self.request_write()')
    s=once(s,'pub struct Server {context:usize,','pub struct Server {input:application_read::Reader,receipt:application_read::Reader,owner:Option<usize>,context:usize,')
    s=once(s,'second_flush:Ghost<Write>,','second_flush:Ghost<Write>,request_input:Ghost<application_read::Reader>,response_input:Ghost<application_read::Reader>,')
    s=once(s,'    pub closed spec fn second_flush(&self)->Write','    pub closed spec fn request_input(&self)->application_read::Reader{self.request_input@}\n    pub closed spec fn response_input(&self)->application_read::Reader{self.response_input@}\n    pub closed spec fn second_flush(&self)->Write')
    s=once(s,'        &&& self.second_flush().valid()', '        &&& passed(self.request_input(),self.order().ciphertext(),61466) && passed(self.response_input(),self.response().ciphertext(),61466)\n        &&& self.second_flush().valid()')
    s=once(s,'second_flush:Ghost<Option<Write>>,tried:bool','second_flush:Ghost<Option<Write>>,request_input:Ghost<Option<application_read::Reader>>,tried:bool')
    s=once(s,'    pub closed spec fn second_flush(&self)->Option<Write>', '    pub closed spec fn request_input(&self)->Option<application_read::Reader>{self.request_input@}\n    pub closed spec fn second_flush(&self)->Option<Write>')
    s=once(s,'        &&& self.grant().is_some()==self.second_flush()', '        &&& self.grant().is_some()==self.request_input().is_some()\n        &&& (self.request_input() matches Some(r) ==> passed(r,o.ciphertext(),61466))\n        &&& (self.ack().is_some() ==> passed(self.reader(),self.response().unwrap().ciphertext(),61466))\n        &&& self.grant().is_some()==self.second_flush()')
    p.write_text(s+'\ninclude!("application_input_steps.rs.in");\n')
    p=src/'application_steps.rs.in';s=p.read_text()
    s=once(s,'Server{context:*context,','Server{input:Reader::new(61466),receipt:Reader::new(32),owner:None,context:*context,')
    s=once(s,'Work{order,','Work{incoming:Reader::new(61466),order,')
    s=once(s,'{self.second matches Some(s) ==> s.writer.valid() && s.writer.wire()==confined_boundary::effects::frame(s.bytes@)}','''{
            self.input.valid() && self.input.maximum()==61466 && self.receipt.valid() && self.receipt.maximum()==32
                && (self.second matches Some(s) ==> s.writer.valid() && s.writer.wire()==confined_boundary::effects::frame(s.bytes@))
        }''')
    s=once(s,'        w.grant=Some(Ghost(log));','        w.grant=Some(Ghost(log));\n        self.servers[i].owner=Some(socket);')
    a=s.index('    fn server(&self');b=s.index('    pub fn peer',a);m=s[a:b]
    m=once(m,'        ensures out matches', '''        ensures self.contexts().index_of_first(ctx)==match out{Some(i)=>Some(i as int),None=>None},
                out matches''')
    m=once(m,'        let mut i=0;', '''        proof {self.contexts().index_of_first_ensures(ctx);}
            let mut i=0;''')
    m=once(m,'invariant i<=self.servers.len(),','invariant i<=self.servers.len(),forall|j:int| 0<=j<i ==> #[trigger] self.contexts()[j]!=ctx,')
    m=once(m,'{return Some(i);}','''{
                    assert(self.contexts()[i as int]==ctx);
                    assert(self.contexts().contains(ctx));
                    proof {self.contexts().index_of_first_ensures(ctx);}
                    assert(self.contexts().index_of_first(ctx).is_some());
                    let ghost first=self.contexts().index_of_first(ctx).unwrap();
                    assert(first<=i) by {if i<first {assert(self.contexts()[i as int]!=ctx);}}
                    assert(i<=first) by {if first<i {assert(self.contexts()[first]!=ctx);}}
                    return Some(i);
                }''')
    m=once(m,"}None","}proof {self.contexts().index_of_first_ensures(ctx);}None")
    s=s[:a]+'''    pub open spec fn contexts(&self)->Seq<usize>{self.servers().map(|_:int,s:Server|s.id())}
    '''+m+s[b:]
    s=once(s,'receipt_write:None,second_flush:Ghost(None),','receipt_write:None,second_flush:Ghost(None),request_input:Ghost(None),')
    s=once(s,'second_flush:Ghost(w.second_flush@.unwrap())','second_flush:Ghost(w.second_flush@.unwrap()),request_input:Ghost(w.request_input@.unwrap()),response_input:Ghost(w.incoming)')
    s=once(s,'    pub fn server_receive(&mut self,ctx:usize,bytes:Vec<u8>)','    fn server_receive(&mut self,ctx:usize,bytes:Vec<u8>,Ghost(read):Ghost<Reader>)')
    a=s.index('    fn server_receive');b=s.index('    pub fn respond',a)
    section=once(s[a:b],'requires old(self).valid(),','requires old(self).valid(),passed(read,bytes@,61466),')
    section=once(section,'        w.second_flush=Ghost(Some(flushed));','        w.request_input=Ghost(Some(read));\n        w.second_flush=Ghost(Some(flushed));')
    s=s[:a]+section+s[b:]
    s=once(s,'    pub fn client_receive(&mut self,socket:usize,bytes:Vec<u8>)','    fn client_receive(&mut self,socket:usize,bytes:Vec<u8>)')
    a=s.index('    fn client_receive');b=s.index('    pub fn progress',a)
    s=s[:a]+once(s[a:b],'requires old(self).valid(),','requires old(self).valid(),socket<old(self).seats().len(),old(self).seats()[socket as int].account() matches Account::Active(w) && passed(w.reader(),bytes@,61466),')+s[b:]
    p.write_text(s)

    p=src/'owned_records.rs';s=p.read_text()
    s=once(s,'    pub fn status(&self)', '''    pub fn payload(&self)->(b:&[u8]) requires self.valid(),ensures b@==self.wire().skip(4),{&self.bytes[4..]}
        pub fn status(&self)''')
    p.write_text(s)

    # The response writer retains its own game grant and publication through a late receipt.
    records=src/'owned_records.rs'
    s=once(records.read_text(),"bytes:Vec<u8>, part:Part,", "origin:Option<Origin>, bytes:Vec<u8>, part:Part,")
    s=once(s,"Self{bytes,part:Part::Header","Self{origin:None,bytes,part:Part::Header")
    s=once(s,"        &&& 4<self.wire().len()", "        &&& (self.origin() matches Some(o) ==> o.identifies(self.wire()))\n        &&& 4<self.wire().len()")
    for method in ("progress","returned"):
        start=s.index("    pub fn "+method+"(")
        stop=s.index("\n    {",start)
        s=s[:start]+once(s[start:stop],"ensures final(self).valid()", "ensures final(self).origin()==old(self).origin(),final(self).valid()")+s[stop:]
    records.write_text(s+'\ninclude!("application_read_origin.rs.in");\n')
    root=src/'owned_application.rs'
    s=once(root.read_text(),"        &&& self.port().address()==self.home()", """        &&& (self.writer(Output::Response) matches Some(w) ==> w.origin().is_some() && w.origin().unwrap().published().is_prefix_of(log))
        &&& self.port().address()==self.home()""")
    root.write_text(s)
    steps=src/'application_steps.rs.in'
    s=once(steps.read_text(),"            if let Account::Active(w)=self.seats()[i].account()", """            if let Some(w)=self.seats()[i].writer(Output::Response){
                let p=w.origin().unwrap().published();
                assert forall|j:int| 0<=j<p.len() implies p[j]==self.log()[j] by {assert(p[j]==old_state.log()[j]);}
            }
            if let Account::Active(w)=self.seats()[i].account()""")
    s=once(s,"w.response_write=Some(Write::new(ct.as_slice()));","w.response_write=Some(Write::response(ct.as_slice(),ep.context,socket,ep.attempt,Ghost(w.grant().unwrap()),Ghost(log)));")
    steps.write_text(s)
