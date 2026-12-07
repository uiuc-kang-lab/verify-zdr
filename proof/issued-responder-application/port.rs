// Included in bridge, where the issued reply owns its private Channel.
verus! {
pub struct Closed<I:crate::effects::Io> { io:I }
impl<I:crate::effects::Io> Closed<I> {
    pub closed spec fn input(&self)->Seq<u8> {self.io.received()}
    pub closed spec fn flushes(&self)->Seq<Seq<u8>> {self.io.flushed()}
    pub closed spec fn output(&self)->Seq<u8> {self.io.observed()}
}

// Only a complete final-flight delivery can construct the application port.
pub struct Port<P:Primitives,I:crate::effects::Io> {
    ready: crate::effects::measured_prelude::dummy_epoch::Ready<P>, io:I, origin:Ghost<Return>,
}
impl<P:Primitives,I:crate::effects::Io> Port<P,I> {
    pub closed spec fn ready(&self)->crate::effects::measured_prelude::dummy_epoch::Ready<P> {self.ready}
    pub closed spec fn returned(&self)->Return {self.origin@}
    pub closed spec fn input(&self)->Seq<u8> {self.io.received()}
    pub closed spec fn flushes(&self)->Seq<Seq<u8>> {self.io.flushed()}
    pub closed spec fn output(&self)->Seq<u8> {self.io.observed()}
    pub open spec fn tied(&self)->bool {
        let c=self.returned().issue.offered.claim;let t=self.ready().channel();
        &&& self.ready().limits()==(c.request,c.response)
        &&& t.session()==(Session{key:c.key,binding:c.binding}) && t.endpoint()==Endpoint::Server
        &&& t.transcript().len()==2 && t.sent().len()==0 && t.received().len()==0
    }
    pub(crate) fn close(self)->(c:Closed<I>) ensures c.input()==self.input(),c.output()==self.output(),c.flushes()==self.flushes(),
    {Closed{io:self.io}}
}

pub(crate) fn commit<P:Primitives,I:crate::effects::Io>(mut reply:Reply<P>,context:usize,mut io:I)
    ->(out:Result<Port<P,I>,Closed<I>>)
    requires reply.at()<=52,reply.attached(reply.returned(),reply.channel().transcript()[0]),
    ensures match out {
        Ok(p)=>{let claim=reply.returned().issue.offered.claim;
            &&& context==reply.owner().id && !reply.owner().to_service && reply.at()==0 && !reply.halted()
            &&& p.ready().channel()==reply.channel() && p.ready().limits()==reply.limits()
            &&& p.tied() && p.returned()==reply.returned()
            &&& p.flushes()==io.flushed().push(p.output())
            &&& p.input()==io.received() && p.output()==io.observed()+reply.wire()
        },
        Err(c)=>c.flushes()==io.flushed() && c.input()==io.received() && crate::effects::extension(io.observed(),c.output(),reply.wire())
            && (reply.at()!=0 || reply.halted() || context!=reply.owner().id || reply.owner().to_service ==> c.output()==io.observed()),
    },
{
    let ghost before=io.observed();
    proof {assert(reply.wire().take(0) =~= Seq::<u8>::empty());}
    if reply.stream.position()!=0 {return Err(Closed{io});}
    let address=Route{id:context,to_service:false};
    let frame=match reply.take(address,52) {Some(Chunk::Data(bytes))=>bytes,_=>return Err(Closed{io})};
    proof {reply.stream.width();assert(frame@ =~= reply.wire());}
    if !io.write_all(&frame) {return Err(Closed{io});}
    if !io.flush() {return Err(Closed{io});}
    let ready=crate::effects::measured_prelude::dummy_epoch::issued_ready(reply.transport,reply.request,reply.response);
    Ok(Port{ready,io,origin:reply.report})
}

pub struct Awaiting<I:crate::effects::Io> {io:I, ciphertext:Vec<u8>, origin:Ghost<Return>}
impl<I:crate::effects::Io> Awaiting<I> {
    pub closed spec fn input(&self)->Seq<u8>{self.io.received()}
    pub closed spec fn flushes(&self)->Seq<Seq<u8>> {self.io.flushed()}
    pub closed spec fn output(&self)->Seq<u8>{self.io.observed()}
    pub closed spec fn ciphertext(&self)->Seq<u8>{self.ciphertext@}
    pub closed spec fn returned(&self)->Return{self.origin@}
    pub fn stop(self)->(closed:Closed<I>)
        ensures closed.input()==self.input(),closed.output()==self.output(),closed.flushes()==self.flushes(),
    {Closed{io:self.io}}
    // This is the original service's strict read of a framed 32-byte receipt.
    pub fn receipt<D:crate::effects::Hash>(mut self)->(out:(bool,Closed<I>))
        ensures out.1.output()==self.output(),out.1.flushes()==self.flushes(),
            out.0 ==> out.1.input()==self.input()+crate::effects::frame(D::digest(self.ciphertext())@),
            out.1.input()==self.input()+crate::effects::frame(D::digest(self.ciphertext())@) ==> out.0,
    {
        let mut receipt=[0u8;32];
        let ghost start=self.io.received();
        let receipt_result=crate::effects::read_frame(&mut self.io,&mut receipt,32);
        proof {
            if self.io.received()==start+crate::effects::frame(D::digest(self.ciphertext@)@) {
                let packet=choose|packet:Seq<u8>| self.io.received()==start+packet
                    && crate::effects::frame_read(receipt_result,packet,receipt@,32);
                assert((start+packet).skip(start.len() as int) =~= packet);
                assert((start+crate::effects::frame(D::digest(self.ciphertext@)@)).skip(start.len() as int) =~= crate::effects::frame(D::digest(self.ciphertext@)@));
                assert(packet == crate::effects::frame(D::digest(self.ciphertext@)@));
                assert(packet.len()==36);
                assert(crate::offer::word_bytes(32)==seq![0u8,0u8,0u8,32u8]) by (compute);
                assert(crate::offer::word(packet,0)==32);
                if let Ok(n)=receipt_result {
                    assert(n==32);
                    assert(receipt@ =~= packet.skip(4));
                    assert(packet.skip(4) =~= D::digest(self.ciphertext@)@);
                }
            }
        }
        let received=match receipt_result {Ok(n)=>n,Err(_)=>return(false,Closed{io:self.io})};
        let digest=D::sha256(&self.ciphertext);
        if received!=32 || !crate::same_digest(&receipt,&digest) {return(false,Closed{io:self.io});}
        proof {assert(receipt@.take(32) =~= receipt@);}
        (true,Closed{io:self.io})
    }
}
impl<P:Primitives,I:crate::effects::Io> Port<P,I> {
    pub(crate) fn answer(mut self,body:usize)->(out:Result<Awaiting<I>,Closed<I>>)
        ensures ({
            let wire=crate::effects::measured_prelude::dummy_epoch::response(self.ready(),body as nat);
            match out {
                Ok(a)=>a.flushes()==self.flushes().push(a.output()) && a.output()==self.output()+wire && a.returned()==self.returned()
                    && a.ciphertext()==wire.skip(4) && a.ciphertext().len()==body+26
                    && body<=self.ready().limits().1
                    && crate::effects::measured_prelude::dummy_epoch::admitted(self.ready(),a.input(),self.input()),
                Err(c)=>c.flushes()==self.flushes() && crate::effects::extension(self.output(),c.output(),wire)
                    && (c.output()!=self.output() ==> body<=self.ready().limits().1
                        && crate::effects::measured_prelude::dummy_epoch::admitted(self.ready(),c.input(),self.input())),
            }
        }),
    {
        match crate::effects::measured_prelude::dummy_epoch::answer_ciphertext::<I,P>(self.ready,&mut self.io,body) {
            Ok(ciphertext)=>Ok(Awaiting{io:self.io,ciphertext,origin:self.origin}),
            Err(_)=>Err(Closed{io:self.io}),
        }
    }
}
}
