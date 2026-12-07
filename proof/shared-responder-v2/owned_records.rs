//! Private records for one honest application call. The response is built by
//! the same Gate, handler interface and encoder used in composition::serve.
use confined_boundary::{composition::{self,Handler},preimage,records,Completion,Gate,RequestDisposition};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct Buffers {pub record:usize,pub encrypted:usize,pub incoming:usize,pub plaintext:usize}

pub open spec fn buffers_fit(b:Buffers,n:nat,r:u32)->bool {
    n<=61440 && b.record==n+9 && b.encrypted==n+25 && b.incoming>=61466 && b.plaintext>=r+10
}
pub fn buffers_ok(b:Buffers,n:usize,r:u32)->(ok:bool)
    requires r<=61440, ensures ok==buffers_fit(b,n as nat,r),
{
    n<=61440 && b.record==n+9 && b.encrypted==n+25 && b.incoming>=61466 && b.plaintext>=r as usize+10
}
pub open spec fn request(id:[u8;8],body:Seq<u8>)->Seq<u8> {seq![1u8]+id@+body}

pub fn encode(id:&[u8;8],body:&[u8],q:u32)->(out:Option<Vec<u8>>)
    ensures out.is_some()==(q<=61440 && body.len()<=q),
        out matches Some(v) ==> v@==request(*id,body@) && records::request_valid(v@,q as usize),
{
    if q>61440 || body.len()>q as usize {return None;}
    let mut record=vec![0u8;body.len()+9];
    record[0]=1;
    preimage::copy_at(&mut record,1,id);
    preimage::copy_at(&mut record,9,body);
    assert(record@ =~= request(*id,body@));
    Some(record)
}

pub struct Produced<H:Handler> {
    record:Vec<u8>, before:Ghost<H>, output:Ghost<Seq<u8>>, completion:Ghost<Completion>,
}
impl<H:Handler> Produced<H> {
    pub closed spec fn bytes(&self)->Seq<u8> {self.record@}
    pub closed spec fn before(&self)->H {self.before@}
    pub closed spec fn output(&self)->Seq<u8> {self.output@}
    pub closed spec fn completion(&self)->Completion {self.completion@}
    pub open spec fn valid(&self,req:Seq<u8>,r:u32)->bool {
        &&& self.output().len()==r
        &&& self.before().allowed(req.skip(9),self.output(),self.completion())
        &&& composition::response_for(req,self.output(),self.completion(),self.bytes(),r as usize)
    }
    pub fn bytes_ref(&self)->(b:&[u8]) ensures b@==self.bytes(), {&self.record}
    pub fn into_bytes(self)->(b:Vec<u8>) ensures b@==self.bytes(), {self.record}
}
pub fn produce<H:Handler>(handler:&mut H,record:&[u8],r:u32)->(p:Produced<H>)
    requires old(handler).ready(),record.len()>=9,r<=61440,
    ensures final(handler).ready(),p.valid(record@,r),p.before()==*old(handler),
        final(handler).calls()==old(handler).calls().push((record@.skip(9),p.output(),p.completion())),
{
    let ghost before=*handler;
    let mut gate=Gate::new();
    let _admitted=gate.admit(RequestDisposition::DecryptedAndWellFormed);
    let _entered=gate.enter_handler();
    assert(_admitted && _entered);
    let mut response=vec![0u8;r as usize+10];
    let buffer=response.as_mut_slice();
    let completion=handler.invoke(&record[9..],&mut buffer[10..]);
    let ghost output=buffer@.skip(10);
    assert(buffer.len()==r+10);
    let n=composition::encode_response(&mut gate,buffer,record,completion);
    let ghost value=buffer@.take(n as int);
    assert(composition::response_for(record@,output,completion,value,r as usize));
    response.truncate(n);
    assert(response@ =~= value);
    Produced{record:response,before:Ghost(before),output:Ghost(output),completion:Ghost(completion)}
}
}

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Part {Header,Body,Flush,Done,Failed}
pub struct Write {
    bytes:Vec<u8>, part:Part, cursor:usize,
}
impl Write {
    pub closed spec fn wire(&self)->Seq<u8>{self.bytes@}
    pub closed spec fn part(&self)->Part{self.part}
    pub closed spec fn cursor(&self)->usize{self.cursor}
    pub open spec fn valid(&self)->bool {
        &&& 4<self.wire().len()<=61470 && self.cursor()<=self.wire().len()
        &&& (self.part()==Part::Header ==> self.cursor()<=4)
        &&& (self.part()==Part::Body ==> 4<=self.cursor())
        &&& (self.part()==Part::Flush || self.part()==Part::Done ==> self.cursor()==self.wire().len())
    }
    pub open spec fn limit(&self)->int {
        match self.part(){Part::Header=>4,Part::Body=>self.wire().len() as int,_=>self.cursor() as int}
    }
    pub fn new(body:&[u8])->(w:Self)
        requires 0<body.len()<=61466,
        ensures w.valid(),w.wire()==confined_boundary::effects::frame(body@),w.part()==Part::Header,w.cursor()==0,
    {
        let mut h=[0u8;4];
        confined_boundary::offer::write_word(&mut h,0,body.len() as u32);
        assert(h@.subrange(0,4) =~= h@);
        let mut bytes=Vec::with_capacity(body.len()+4);
        bytes.extend_from_slice(&h);
        bytes.extend_from_slice(body);
        assert(bytes@ =~= h@+body@);
        Self{bytes,part:Part::Header,cursor:0}
    }
    pub fn status(&self)->(p:Part) ensures p==self.part(),{self.part}
    pub fn progress(&mut self,n:usize)->(b:&[u8])
        requires old(self).valid(),
        ensures final(self).valid(),final(self).wire()==old(self).wire(),final(self).part()==old(self).part(),
            final(self).cursor() as int==old(self).cursor() as int+
                (if n<=old(self).limit()-old(self).cursor(){n as int}else{0int}),
            b@==old(self).wire().subrange(old(self).cursor() as int,final(self).cursor() as int),
    {
        let end=match self.part {Part::Header=>4,Part::Body=>self.bytes.len(),_=>self.cursor};
        let before=self.cursor;
        if n<=end-before {self.cursor+=n;}
        &self.bytes[before..self.cursor]
    }
    pub fn returned(&mut self,ok:bool)->(applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).wire()==old(self).wire(),final(self).cursor()==old(self).cursor(),
            applied==(!matches!(old(self).part(),Part::Done|Part::Failed) && (!ok || old(self).cursor()==old(self).limit())),
            final(self).part()==if !applied {old(self).part()}else if !ok {Part::Failed}else{
                match old(self).part(){Part::Header=>Part::Body,Part::Body=>Part::Flush,_=>Part::Done}},
    {
        if matches!(self.part,Part::Done|Part::Failed){return false;}
        if !ok {self.part=Part::Failed;return true;}
        match self.part {
            Part::Header if self.cursor==4=>self.part=Part::Body,
            Part::Body if self.cursor==self.bytes.len()=>self.part=Part::Flush,
            Part::Flush=>self.part=Part::Done,_=>return false,
        }
        true
    }
}
}
