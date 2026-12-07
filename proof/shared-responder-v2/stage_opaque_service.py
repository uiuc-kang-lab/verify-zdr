"""Check the one-use service record continuation on a retained worker or a private game split."""
from pathlib import Path
from stage_certified_socket import joined

HERE = Path(__file__).resolve().parent
RAW = HERE / "opaque_record_service.rs"
COMPARE = HERE / "opaque_service_comparison.rs"
INPUTS = (Path(__file__), RAW, COMPARE)
once = joined.once
MODULE = "effects::measured_prelude::owned"

EXACT = """        ({
            let admitted=old(transport).incoming(ciphertext@) matches Some(p) && records::request_valid(p,maximum_request);
            let enabled=old(gate).fresh() && old(transport).exact_open() && maximum_request<=61440 && maximum_response<=61440
                && 25<=ciphertext.len()<=maximum_request+25 && old(request).len()+16==ciphertext.len()
                && old(response).len()==maximum_response+10 && old(encrypted).len()==maximum_response+26;
            enabled ==> ({
                &&& result.is_ok()==admitted && (final(handler).calls()!=old(handler).calls())==admitted
                &&& !admitted ==> result==Err(if old(transport).incoming(ciphertext@).is_some(){Failure::Protocol}else{Failure::Crypto})
                &&& old(transport).record_counts() matches Some((n,m)) ==> final(transport).record_counts()==Some((n+1,m+if admitted{1nat}else{0nat}))
            })
        }),
"""
EXTRA = """            &&& out.write_calls().len()>=2 ==> out.sent().len()>=4
            &&& out.read_result().is_some()==(ctx==self.finished().address().0 && w.limits().0<=61440 && w.limits().1<=61440)
            &&& out.operations().0==(if out.request_wire() matches Some(wire) && 25<=wire.len()<=w.limits().0+25 {1nat}else{0nat})
            &&& out.operations().1==(if out.request_plain().is_some(){1nat}else{0nat})
            &&& out.operations().0==0 && out.read_result().is_none() ==> out.returned()==Err(super::super::Error::Protocol)
            &&& out.request_wire() matches Some(wire) ==> ({
                let decrypted=w.channel().incoming(wire);
                &&& out.operations().0==0 ==> out.returned()==Err(super::super::Error::Protocol)
                &&& out.operations().0==1 && decrypted.is_none() ==> out.returned()==Err(super::super::Error::Channel(Failure::Crypto))
                &&& out.operations().0==1 && decrypted.is_some() && !records::request_valid(decrypted.unwrap(),w.limits().0 as usize)
                    ==> out.returned()==Err(super::super::Error::Channel(Failure::Protocol))
            })
            &&& out.request_plain().is_some()==(out.request_wire() matches Some(wire)
                && 25<=wire.len()<=w.limits().0+25 && w.channel().incoming(wire).is_some()
                && records::request_valid(w.channel().incoming(wire).unwrap(),w.limits().0 as usize))
            &&& out.response_attempt().is_some()==out.request_plain().is_some()
"""

def transport(root):
    p=root.with_name("composition.rs")
    s=p.read_text()
    a="pub trait Transport {"
    s=once(s,a,a+"""
    open spec fn record_counts(&self)->Option<(nat,nat)> {None}
    open spec fn exact_open(&self)->bool {false}
    open spec fn exact_seal(&self)->bool {false}
""")
    a="    fn open(&mut self, ciphertext: &[u8], plaintext: &mut [u8]) -> (result: Result<usize, Failure>)\n        ensures "
    s=once(s,a,a+"""old(self).exact_open() && 16<=ciphertext.len()<=65535 && old(plaintext).len()==ciphertext.len()-16 ==> ({
                &&& old(self).record_counts() matches Some((n,m)) ==> final(self).record_counts()==Some((n+1,m))
                &&& result.is_err() ==> result==Err(Failure::Crypto)
                &&& result.is_ok()==old(self).incoming(ciphertext@).is_some()
                &&& result matches Ok(n) ==> n==ciphertext.len()-16 && final(self).exact_seal()
            }),
            """)
    a="    fn seal(&mut self, plaintext: &[u8], ciphertext: &mut [u8]) -> (result: Result<usize, Failure>)\n        ensures "
    s=once(s,a,a+"""old(self).exact_seal() && plaintext.len()<=65519 && old(ciphertext).len()>=plaintext.len()+16
                ==> result==Ok((plaintext.len()+16) as usize) && (old(self).record_counts() matches Some((n,m)) ==> final(self).record_counts()==Some((n,m+1))),
            """)
    a="        old(gate).terminal() ==> final(handler).calls() == old(handler).calls()"
    pos=s.index("pub fn serve<T: Transport, H: Handler>");end=s.index("/// Construct and encrypt the exact authorized client request",pos)
    s=s[:pos]+once(s[pos:end],a,EXACT+a)+s[end:]
    p.write_text(s)
    p=root.with_name("noise_nk.rs")
    a='impl<P:Primitives> Transport for Channel<P> {'
    n=once(p.read_text(),"pub fn open_once(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>)\n        ensures ","pub fn open_once(&mut self,ciphertext:&[u8],plaintext:&mut[u8])->(result:Result<usize,Failure>)\n        ensures result.is_err() ==> result==Err(Failure::Crypto),\n            ")
    n=once(n,"    pub closed spec fn send_key(&self)->Seq<u8>", "    pub closed spec fn packet_counts(&self)->(nat,nat){(self.open_count@,self.seal_count@)}\n    pub closed spec fn send_key(&self)->Seq<u8>")
    p.write_text(once(n,a,a+"""
    open spec fn record_counts(&self)->Option<(nat,nat)>{Some(self.packet_counts())}
    open spec fn exact_open(&self)->bool {!self.failed() && !self.receive_used() && !self.send_used()}
    open spec fn exact_seal(&self)->bool {!self.failed() && !self.send_used()}
"""))

def service(root):
    p=root.with_name("effects.rs")
    s=p.read_text()
    an="pub fn write_frame<I:Io>(io:&mut I,bytes:&[u8],maximum:usize)->(result:Result<(),Error>)\n    ensures "
    s=once(s,an,an+"final(io).log().len()>=old(io).log().len()+2 ==> final(io).observed().len()>=old(io).observed().len()+4,\n            ")
    an="pub fn accept<I:Io>(self,ctx:usize,io:&mut I)->(out:Result<(),super::super::Error>)\n        ensures "
    s=once(s,an,an+"old(io).received().is_prefix_of(final(io).received()),\n            ")
    a="&&& o.valid() && w.producer()==o.producer() && w.who()==o.who() && !w.consumed()"
    s=once(s,a,a+"\n    &&& w.channel().exact_open() && w.limits()==(request,response)")
    # Reuse the predecessor's exact framing, actual call to composition::serve, write and digest.
    s=once(s,"    start:Ghost<Ready<K,H>>,handler:Ghost<H>,request:Ghost<Option<Seq<u8>>>,clear:Ghost<Option<Seq<u8>>>,","    ops:Ghost<(nat,nat)>,start:Ghost<Ready<K,H>>,handler:Ghost<H>,request:Ghost<Option<Seq<u8>>>,clear:Ghost<Option<Seq<u8>>>,")
    s=once(s,"    pub closed spec fn source(&self)->Ready<K,H>{self.start@}", "    pub closed spec fn operations(&self)->(nat,nat){self.ops@}\n    pub closed spec fn source(&self)->Ready<K,H>{self.start@}")
    b=s.index("pub struct ServiceStreamReport<")
    a=s.index("impl<'run,S:server::Primitives<Handshake=nk::Handshake<K>>,K:nk::Primitives,H:Handler> SourceAuthorized",b)
    m=s.index("    pub fn serve_stream<I:Io>",a)
    body=s.index("    {\n        let mut worker=self.completed.worker;",m)
    end=s.index("\n    }\n}",body)+len("\n    }\n}")
    report=s[b:s.index("pub open spec fn stream_invocation",b)]
    inv=s[s.index("pub open spec fn stream_invocation",b):a]
    def generic(v):
        return v.replace("ServiceStreamReport","RecordStreamReport").replace("Ready<K,H>","RecordWorker<T,H>").replace("K:nk::Primitives","T:Transport").replace("<'run,K,H>","<'run,T,H>").replace("stream_invocation","record_invocation").replace("stream_response","record_response")
    worker="""
pub struct RecordWorker<T:Transport,H:Handler>{transport:T,function:H,req:u32,resp:u32}
impl<T:Transport,H:Handler> RecordWorker<T,H>{
    pub closed spec fn channel(&self)->T{self.transport}
    pub closed spec fn producer(&self)->H{self.function}
    pub closed spec fn limits(&self)->(u32,u32){(self.req,self.resp)}
    pub fn new(transport:T,function:H,req:u32,resp:u32)->(v:Self)
        ensures v.channel()==transport && v.producer()==function && v.limits()==(req,resp),
    {Self{transport,function,req,resp}}
}
"""
    header=s[m:body]
    # Wrappers and core share public cut predicates but no shared executable owner or ticket.
    pos="            &&& out.request_plain().is_some()==(out.after().calls()!=w.producer().calls())"
    header=once(header,pos,EXTRA+pos)
    core=generic(header).replace("pub fn serve_stream<I:Io>(self,ctx:usize,io:&mut I)","pub fn run<'run,S:server::Primitives,I:Io>(self,address:usize,ctx:usize,io:&mut I)").replace("requires self.valid(),","requires self.producer().ready(),self.channel().exact_open(),self.channel().record_counts().is_some(),").replace("let w=self.finished().worker();","let w=self;")
    core=once(core,"            &&& source_record::<S,K,H>(self.finished().original(),w,self.finished().first(),self.finished().second())\n","")
    core=core.replace("self.finished().address().0","address")
    run=generic(s[body:end]).replace("let mut worker=self.completed.worker;","let mut worker=self;").replace("self.completed.ctx","address").replace("self.completed.brand","core::marker::PhantomData")
    run=once(run,"result:Err(super::super::Error::Protocol),start:Ghost(before)","result:Err(super::super::Error::Protocol),ops:Ghost((0,0)),start:Ghost(before)")
    run=once(run,"        out.handler=Ghost(worker.function);","""        let ghost (n,m)=before.channel().record_counts().unwrap();
        let ghost (nn,mm)=worker.transport.record_counts().unwrap();
        out.ops=Ghost(((nn-n) as nat,(mm-m) as nat));
        out.handler=Ghost(worker.function);""")
    completed=header.replace("self.valid()","source_record::<S,K,H>(self.original(),self.worker(),self.first(),self.second()),self.worker().producer().ready()").replace("self.finished().","self.")
    wrapper="""
    {
        let ghost before=self.worker;
        let w=self.worker;
        let actor=RecordWorker::new(w.transport,w.function,w.req,w.resp);
        let report=actor.run::<S,I>(self.ctx,ctx,io);
        ServiceStreamReport{result:report.result,ops:report.ops,start:Ghost(before),handler:report.handler,request:report.request,
            clear:report.clear,attempt:report.attempt,input:report.input,read:report.read,output:report.output,writes:report.writes}
    }
}"""
    authorized=s[a:m]+header+"    {self.completed.serve_stream(ctx,io)}\n}"
    code=worker+generic(report)+generic(inv)+"impl<T:Transport,H:Handler> RecordWorker<T,H>{\n"+core+run+"\n"+s[a:m].replace("SourceAuthorized","SourceCompleted")+completed+wrapper+"\n"+authorized
    p.write_text(s[:a]+code+s[end:])

def attach(entries):
    root=entries["confined_boundary"][0]
    transport(root)
    service(root)
    p=entries["issued_outputs"][0]
    p.write_text(once(p.read_text(),"pub mod issued_public;","pub mod issued_public;\npub mod opaque_record_service;\npub mod opaque_service_comparison;"))
    p.with_name(RAW.name).write_bytes(RAW.read_bytes())
    p.with_name(COMPARE.name).write_bytes(COMPARE.read_bytes())


CONTROLS = (
    ("decrypt_external_request_with_outgoing_key", "issued_outputs", RAW.name, "opaque_record_service", "RawPacket::open",
     "self.primitive.open(&self.rx,0,&empty,c,p)", "self.primitive.open(&self.tx,0,&empty,c,p)"),
    ("forget_failed_authentication_charge", "issued_outputs", RAW.name, "opaque_record_service", "RawPacket::open",
     "self.opens=Ghost(self.opens@+1);", "self.opens=Ghost(self.opens@);"),
    ("serve_foreign_measured_context", "confined_boundary", "effects.rs", MODULE, "SourceCompleted::serve_stream",
     "let report=actor.run::<S,I>(self.ctx,ctx,io);", "let report=actor.run::<S,I>(ctx,ctx,io);"),
    ("claim_equal_selected_response_without_handler_choice", "issued_outputs", COMPARE.name, "opaque_service_comparison", "compare_traces",
     "&&& same_handler_choice(a,b) ==> ({", "&&& true ==> ({"),
    ("erase_emitted_bytes_after_failed_flush", "issued_outputs", COMPARE.name, "opaque_service_comparison", "write_result",
     "ensures a.writes==b.writes && a.prefix==b.prefix && a.result==b.result,",
     "ensures a.writes==b.writes && a.prefix==b.prefix && a.result==b.result && (a.result.is_err() ==> a.prefix.len()==0),"),
)
