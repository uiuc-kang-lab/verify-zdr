mod read;
use confined_boundary::effects::{self,Error,Io};
use vstd::prelude::*;
verus! {
pub struct StopAt { pub pos:usize, pub marker:u8 }
impl read::Stop for StopAt {
    open spec fn rule(&self)->read::Rule {|s:Seq<u8>|s.len()==self.pos || (s.len()>0 && s.last()==self.marker)}
    fn stop(&self,s:&[u8])->(r:bool){s.len()==self.pos || (s.len()>0 && s[s.len()-1]==self.marker)}
}
}
// The receiver consumes every available byte before reporting an exhausted exact read.
verus! {
struct Supply<'a>{data:&'a[u8],n:usize,calls:Vec<usize>,history:Ghost<effects::Calls>}
impl<'a> Supply<'a>{fn new(data:&'a[u8])->Self {Supply{data,n:0,calls:Vec::new(),history:Ghost(Seq::empty())}}}
impl Io for Supply<'_>{
    closed spec fn log(&self)->effects::Calls{self.history@}
    #[verifier::prophetic] open spec fn site(&self,_anchor:&Self)->bool{true}
    closed spec fn observed(&self)->Seq<u8>{Seq::empty()}
    closed spec fn received(&self)->Seq<u8>{self.data@.take(if self.n<=self.data.len(){self.n as int}else{self.data.len() as int})}
    fn read_exact(&mut self,b:&mut[u8])->(ok:bool){
        self.calls.push(b.len());
        let start=self.n.min(self.data.len());
        let n=b.len().min(self.data.len()-start);
        b[..n].copy_from_slice(&self.data[start..start+n]);
        self.n=start+n;
        assert(b@.take(n as int) =~= self.data@.subrange(start as int,(start+n) as int));
        assert(self.received() =~= old(self).received()+b@.take(n as int));
        let ghost delta=self.received().skip(old(self).received().len() as int);
        self.history=Ghost(self.history@.push(effects::Call::Read(b.len() as nat,delta,n==b.len())));
        n==b.len()
    }
    fn write_all(&mut self,b:&[u8])->(ok:bool){assert(b@.take(0) =~= Seq::<u8>::empty());
        self.history=Ghost(self.history@.push(effects::Call::Write(b@,self.observed().skip(old(self).observed().len() as int),false)));false}
    fn flush(&mut self)->(ok:bool){self.history=Ghost(self.history@.push(effects::Call::Flush(false)));false}
}
}
fn main(){
    let mut cases=0;
    for seed in [1u8,17,32]{
        let mut packet=[0u8;48];for(i,b)in packet.iter_mut().enumerate(){*b=seed.wrapping_add(i as u8);}
        for gate in 0..=52 {for budget in 0..=52 {for marker in [0,48,seed+7,255]{
            let raw=[&[0u8,0,0,48][..],&packet].concat();
            let expect=(0..budget).find(|&i|i==gate || (i>0 && raw[i-1]==marker)).unwrap_or(budget);
            let chosen=read::read(&StopAt{pos:gate,marker},&packet,budget);
            assert_eq!(&chosen.bytes,&raw[..expect]);
            let mut io=Supply::new(&chosen.bytes);let mut buf=[0xa5;48];
            let result=effects::read_frame(&mut io,&mut buf,48);
            assert_eq!(io.n,expect);
            assert_eq!(result,if expect==52{Ok(48)}else{Err(Error::Io)});
            assert_eq!(io.calls,if expect<4{vec![4]}else{vec![4,48]});
            let n=expect.saturating_sub(4);assert_eq!(&buf[..n],&packet[..n]);
            assert!(buf[n..].iter().all(|&b|b==0xa5));cases+=1;
        }}}
    }
    println!("{cases} source frame reads");
}
