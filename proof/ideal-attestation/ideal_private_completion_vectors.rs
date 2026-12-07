// Prefix supplied by the frozen real Noise/Snow fixture.
// IMPORTED_PEER_AND_TRANSPORT
use confined_boundary::{artifact_loader::{Buffer,Primitives as Loader,Read as Chunk},effects};
use confined_producer::ideal_private_completion::{self as ideal,Selection,Checkpoint,with_scope};
use confined_inference::text::Buffers;
use std::fs::File;
struct Selected;
impl Selection for Selected {const DIGEST:[u8;32]=[MODEL_DIGEST];}
struct Owned(Vec<u8>);
impl Buffer for Owned {fn bytes(&self)->&[u8]{&self.0}}
struct Reader(File);
impl Loader for Reader {
    type Buffer=Owned;type Error=std::io::Error;
    fn allocate(&mut self,n:usize)->Owned {Owned(vec![0;n])}
    fn read_once(&mut self,b:&mut Owned,k:usize)->Chunk<Self::Error>{
        match self.0.read(&mut b.0[k..]){Ok(n)=>Chunk::Progress(n),Err(e)=>Chunk::Failed(e)}
    }
    fn probe_once(&mut self)->Chunk<Self::Error>{
        match self.0.read(&mut [0]){Ok(n)=>Chunk::Progress(n),Err(e)=>Chunk::Failed(e)}
    }
    fn hash(&mut self,b:&Owned)->[u8;32]{Sha256::digest(&b.0).into()}
    fn clear(&mut self,b:&mut Owned){b.0.fill(0);}
}
// PRODUCTION_RECEIPT_HASH
// IMPORTED_SESSION_START
    let good=with_scope(|factory|{
        let owner_address=(71usize,5usize);
        let started=factory.start::<confined_tee::noise::Primitives,_,_,Selected,ReceiptHash>(owner_address,&mut client,&mut primitives,policy,&[0x25;32]);
        let (owner,wire)=match started{Ok(p)=>p,Err(_)=>{assert!(matches!(case,Case::RejectOffer));return false;}};
        client.begin();
        match case {Case::RequestCut(k)=>client.max_bytes=k,Case::ReceiptCut(k)=>client.max_bytes=length+29+k,
            Case::RequestFlush=>client.fail_flush=Some(1),Case::ReceiptFlush=>client.fail_flush=Some(2),_=>{}}
        let private_id=*b"true-ID!";
        let positive=length==13;
        let body=if positive{[b"ZNR1".as_slice(),&1u32.to_be_bytes(),b"hello"].concat()}else{vec![0x91;length]};
        let scratch_len=confined_inference::tokenizer::scratch_capacity(32768).unwrap();
        let mut template=vec![0u8;32768];let mut prompt=vec![0u32;2048];let mut generated=vec![0u32;256];
        let mut scratch=vec![0u32;scratch_len];let mut normalized=vec![0u8;scratch_len];let mut logits=vec![0.0;confined_inference::qwen3::VOCAB];
        let buffers=Buffers{template:&mut template,prompt_tokens:&mut prompt,generated_tokens:&mut generated,
            tokenizer_scratch:&mut scratch,normalized:&mut normalized,logits:&mut logits};
        let (pending,length)=owner.submit(model,private_id,&body,cache,buffers,||false).unwrap();
        if positive{length_sender.send(pending.response_length()).unwrap();}
        let answer=ideal::complete::<_,_,ReceiptHash,_,_>(wire,&mut client,length,pending);
        match answer{
            Ok(Some(a))=>{
                assert_eq!(client.flushes,2);
                assert_eq!(a.address,owner_address);
                if positive{
                    assert_eq!(&a.record[..10],[&[2u8][..],&private_id,&[0u8]].concat());
                    assert_eq!(&a.record[10..],b"Hello");assert_eq!(a.record.len()-10,response_body);
                    assert_ne!(&a.record[10..],vec![32u8;response_body]);
                    let encoded:String=a.record.iter().map(|b|format!("{b:02x}")).collect();
                    println!("selected private record {encoded}");
                }else{assert_eq!(a.record,[&[2u8][..],&private_id,&[1u8]].concat());}
                true
            },
            Err(_)=>false,
            Ok(None)=>panic!("matching owner rejected"),
        }
    });
    let req=length+29;
// IMPORTED_SESSION_END
fn main(){
    let path=std::env::args().nth(1).expect("packed BF16 checkpoint");
    let file=File::open(path).unwrap();
    let n=usize::try_from(file.metadata().unwrap().len()).unwrap();
    let selected=ideal::load::<Reader,Selected>(&mut Reader(file),n,n).unwrap();
    let words=confined_inference::qwen3::LAYERS*2048*2*confined_inference::qwen3::KV_HEADS*confined_inference::qwen3::HEAD_DIM;
    let mut cache=vec![0u32;words];
    session(Case::Good,13,5,&selected,&mut cache);
    for case in [Case::Good,Case::AuthenticatedError,Case::BadTag,Case::WrongId,Case::RequestCut(3),
                 Case::ResponseCut(13),Case::ReceiptCut(35),Case::ReceiptFlush,Case::RejectOffer]{
        session(case,32,17,&selected,&mut cache);
    }
    println!("ten fresh Noise sessions: one true-ID model success and two model rejections released, seven failures released nothing");
}
