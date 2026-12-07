// The checker inserts the original ClientStart constructor and consuming projection.
pub type Digest=[u8;32];
#[derive(Debug)]
pub enum Error{Crypto}
pub struct BoxedCryptoResolver{rng:Option<Rng>}
pub struct Rng{bytes:[u8;32],fail:bool}
impl BoxedCryptoResolver{
    fn resolve_rng(&self)->Option<&Rng>{self.rng.as_ref()}
}
impl Rng{
    fn try_fill_bytes(&self,b:&mut [u8])->Result<(),Error>{
        assert_eq!(b.len(),32);
        if self.fail{b[..13].copy_from_slice(&self.bytes[..13]);return Err(Error::Crypto);}
        b.copy_from_slice(&self.bytes);Ok(())
    }
}
include!("client_constructor.rs");
pub fn read(bytes:[u8;32])->[u8;32]{
    let start=ClientStart::new(BoxedCryptoResolver{rng:Some(Rng{bytes,fail:false})}).unwrap();
    let (out,_)=start.into_effect_parts();assert_eq!(out,bytes);out
}
pub fn errors(){
    assert!(ClientStart::new(BoxedCryptoResolver{rng:None}).is_err());
    assert!(ClientStart::new(BoxedCryptoResolver{rng:Some(Rng{bytes:[19;32],fail:true})}).is_err());
}
