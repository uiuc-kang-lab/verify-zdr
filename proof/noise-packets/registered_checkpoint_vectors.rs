// Ordinary erased callers of the exact loader and registry admission gate.
// These short fixtures test checkpoint selection without loading a decoder.
use confined_boundary::artifact_loader::{Buffer,Primitives,Read,Error};
use confined_producer::checkpoint_port::{load,registered_checkpoint::{accepts,Selection}};
use sha2::{Digest,Sha256};

struct Input { bytes:Vec<u8>, pos:usize }
struct Owned(Vec<u8>);
impl Buffer for Owned { fn bytes(&self)->&[u8]{&self.0} }
impl Primitives for Input {
    type Buffer=Owned;
    type Error=();
    fn allocate(&mut self,n:usize)->Owned {Owned(vec![0;n])}
    fn read_once(&mut self,b:&mut Owned,at:usize)->Read<()> {
        let n=(self.bytes.len()-self.pos).min(b.0.len()-at).min(2);
        b.0[at..at+n].copy_from_slice(&self.bytes[self.pos..self.pos+n]);
        self.pos+=n;
        Read::Progress(n)
    }
    fn probe_once(&mut self)->Read<()> { Read::Progress(usize::from(self.pos<self.bytes.len())) }
    fn hash(&mut self,b:&Owned)->[u8;32] {Sha256::digest(&b.0).into()}
    fn clear(&mut self,b:&mut Owned){b.0.fill(0)}
}
struct A;
struct B;
impl Selection for A {
    const DIGEST:[u8;32]=[86,236,225,251,78,229,107,135,255,103,106,62,90,168,67,48,148,10,196,244,2,244,118,184,218,186,45,33,61,244,195,121];
}
impl Selection for B {
    const DIGEST:[u8;32]=[102,163,97,231,251,14,174,138,26,177,167,25,140,123,215,153,85,80,222,217,207,38,243,165,117,178,203,84,211,54,4,84];
}
fn main(){
    for (wire,correct,other) in [(b"checkpoint A",A::DIGEST,B::DIGEST),(b"checkpoint B",B::DIGEST,A::DIGEST)]{
        let mut policy=[[0u8;32];4];
        policy[1]=correct;
        let mut input=Input{bytes:wire.to_vec(),pos:0};
        let seen=load(&mut input,wire.len(),wire.len(),&policy).unwrap();
        assert_eq!(accepts::<Input,A>(&seen),correct==A::DIGEST);
        assert_eq!(accepts::<Input,B>(&seen),correct==B::DIGEST);
        assert_eq!(input.pos,wire.len());
        policy[1]=other;policy[2]=correct;input.pos=0;
        assert!(matches!(load(&mut input,wire.len(),wire.len(),&policy),Err(Error::DigestMismatch)));
    }
    println!("two SHA-256 checkpoint receipts accepted by their own selection, both cross-selections rejected, both wrong model slots rejected");
}
