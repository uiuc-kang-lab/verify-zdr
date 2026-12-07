use confined_boundary::{composition::{self,Handler},records,Completion,Gate,RequestDisposition};
use confined_inference::{decoder,native_float,text};
use confined_producer::{self as model,PublicProducer as Producer};

verus! {
/// Immutable clear bytes validated against the caller's approved public digest.
pub struct PublicModel<'a, D:Digest> {
    bytes:&'a[u8], expected:[u8;32], marker:core::marker::PhantomData<D>,
}
impl<'a,D:Digest> PublicModel<'a,D> {
    pub closed spec fn bytes(&self)->Seq<u8> {self.bytes@}
    pub closed spec fn approval(&self)->Seq<u8> {self.expected@}
    pub closed spec fn valid(&self)->bool {
        self.bytes().len()==2*confined_inference::qwen3::PARAMETERS && D::hash(self.bytes())==self.approval()
    }
    pub fn checked(bytes:&'a[u8], expected:[u8;32])->(out:Option<Self>)
        ensures out.is_some()==(bytes.len()==2*confined_inference::qwen3::PARAMETERS && D::hash(bytes@)==expected@),
            out matches Some(m) ==> m.valid() && m.bytes()==bytes@ && m.approval()==expected@,
    {
        if bytes.len()!=2*confined_inference::qwen3::PARAMETERS {return None;}
        let actual=D::digest(bytes);
        if !confined_boundary::same_digest(&actual,&expected) {return None;}
        Some(PublicModel{bytes,expected,marker:core::marker::PhantomData})
    }
}

pub open spec fn public_record<K:Aead>(m:Material,wire:Seq<u8>,sealed:Seq<u8>,weights:Seq<u8>,shape:text::Shape,
    request:Seq<u8>,output:Seq<u8>,completion:Completion,record:Seq<u8>)->bool {
    &&& K::open_model(m.rx(),0,Seq::empty(),wire)==Some(request)
    &&& records::request_valid(request,(model::MAX_INPUT+8) as usize)
    &&& output.len()==model::MAX_OUTPUT
    &&& model::permitted_response(decoder::bf16_weights(weights),shape,request,output,completion,record,model::MAX_OUTPUT)
    &&& sealed==K::seal_model(m.tx(),0,Seq::empty(),record)
}

/// For a fixed public model and buffer shape, any same-status honest permitted
/// record for the same authenticated request gives exactly these ciphertext bytes.
pub proof fn agree_at_status<K:Aead>(m:Material,wire:Seq<u8>,sealed:Seq<u8>,weights:Seq<u8>,shape:text::Shape,
    request:Seq<u8>,local:Seq<u8>,lc:Completion,record:Seq<u8>,
    peer:Seq<u8>,pc:Completion,other:Seq<u8>)
    requires public_record::<K>(m,wire,sealed,weights,shape,request,local,lc,record),
        model::permitted_response(decoder::bf16_weights(weights),shape,request,peer,pc,other,model::MAX_OUTPUT),
        peer.len()==model::MAX_OUTPUT,record[9]==other[9],
    ensures record==other,sealed==K::seal_model(m.tx(),0,Seq::empty(),other),
{
    model::response_independent_of_history(decoder::bf16_weights(weights),shape,request,
        local,lc,record,peer,pc,other,model::MAX_OUTPUT);
}

/// The plaintext witness is ghost-only. The sole executable result is the response writer.
pub struct PublicAnswer {
    writer:ExternalWriter, request:Ghost<Seq<u8>>, produced:Ghost<Seq<u8>>,
    completion:Ghost<Completion>, record:Ghost<Seq<u8>>,
}
impl PublicAnswer {
    pub closed spec fn writer(&self)->ExternalWriter {self.writer}
    pub closed spec fn request(&self)->Seq<u8> {self.request@}
    pub closed spec fn output(&self)->Seq<u8> {self.produced@}
    pub closed spec fn completion(&self)->Completion {self.completion@}
    pub closed spec fn record(&self)->Seq<u8> {self.record@}
    pub fn into_writer(self)->(w:ExternalWriter) ensures w==self.writer(), { self.writer }
}

impl ExternalReady {
    /// The public event fixes the answer to every producer cancellation poll for this epoch.
    pub fn answer_public<'a,K:Aead,D:Digest>(mut self,mut primitive:K,model:&PublicModel<'a,D>,
        cache:&'a mut[u32],buffers:text::Buffers<'a>,cancel:bool)->(out:Option<PublicAnswer>)
        requires self.valid(),model.valid(),native_float::native_model(),
        ensures out matches Some(answer) ==> {
            let w=answer.writer(); let wire=self.prefix().skip(4);
            &&& self.state()==ReadState::Ready && self.prefix()==application_frame::frame(wire)
            &&& w.valid() && w.assignment()==self.assignment() && w.cursor()==0
            &&& w.wire()==application_frame::frame(w.ciphertext())
            &&& public_record::<K>(self.material(),wire,w.ciphertext(),model.bytes(),buffers.shape(),
                answer.request(),answer.output(),answer.completion(),answer.record())
            &&& model::status_matches(cancel,answer.completion())
        },
    {
        let ghost entry=self;
        let ghost before=self.prefix();
        let ghost shape=buffers.shape();
        let wire=self.reader.take()?;
        assert(before==application_frame::frame(wire@));
        assert(before.skip(4) =~= wire@);
        let n=wire.len();
        if n<25 || n>model::MAX_INPUT+8+25 {return None;}
        let mut plain=vec![0u8;n-16];
        let empty:[u8;0]=[];
        assert(empty@ =~= Seq::<u8>::empty());
        let rx=primitive.import(&self.material.receive);
        assert(rx.view()==self.material.rx());
        let count=primitive.open(&rx,0,&empty,&wire,&mut plain)?;
        assert(plain@.take(count as int) =~= plain@);
        if !records::validate_request(&plain,model::MAX_INPUT+8) {return None;}
        let mut producer=match Producer::new(model.bytes,cache,buffers,cancel) {
            Ok(p)=>p,Err(())=>return None,
        };
        let mut gate=Gate::new();
        gate.admit(RequestDisposition::DecryptedAndWellFormed);
        gate.enter_handler();
        let mut storage=vec![0u8;model::MAX_OUTPUT+10];
        let response=storage.as_mut_slice();
        let ghost initial=producer;
        let completion=producer.invoke_public(&plain[9..],&mut response[10..]);
        let ghost produced=response@.subrange(10,response.len() as int);
        let length=composition::encode_response(&mut gate,response,&plain,completion);
        let record=&response[..length];
        proof {model::public_external_record(&initial,plain@,produced,completion,record@);}
        let mut encrypted=vec![0u8;record.len()+16];
        let tx=primitive.import(&self.material.send);
        assert(tx.view()==self.material.tx());
        let written=primitive.seal(&tx,0,&empty,record,&mut encrypted);
        assert(encrypted@.take(written as int) =~= encrypted@);
        let ghost ciphertext=encrypted@;
        let mut retained=Vec::new();retained.extend_from_slice(&encrypted);
        assert(retained@==ciphertext);
        let writer=FrameWrite::new(Phase::Response,encrypted)?;
        let result=ExternalWriter{assignment:self.assignment,writer,ciphertext:retained};
        assert(result.valid());
        assert(public_record::<K>(self.material(),before.skip(4),result.ciphertext(),model.bytes(),shape,
            plain@,produced,completion,record@));
        proof {
            assert(entry.state()==ReadState::Ready);
            assert(entry.prefix()==application_frame::frame(before.skip(4)));
            assert(result.assignment()==entry.assignment() && result.cursor()==0);
            assert(result.wire()==application_frame::frame(result.ciphertext()));
            assert(model::status_matches(cancel,completion));
            assert(public_record::<K>(entry.material(),before.skip(4),result.ciphertext(),model.bytes(),shape,
                plain@,produced,completion,record@));
        }
        Some(PublicAnswer{writer:result,request:Ghost(plain@),produced:Ghost(produced),
            completion:Ghost(completion),record:Ghost(record@)})
    }
}
}
