//! Returned private-input calls for the zero-ID CLI. Raw input observations are erased.
use confined_boundary::{offer, prompt::{self,Source}};
use confined_inference::tokenizer;
use owned_application::borrowed_ideal_receipt::late_private_port::PromptSource;
use vstd::prelude::*;

verus! {

pub const MAX_INPUT:usize=16384;
pub const MAX_TOKENS:usize=256;

pub enum End {Eof, Full, Error}
pub struct Cut {
    pub bytes:Seq<u8>, pub end:End, pub tokens:usize,
}
impl Cut {
    pub open spec fn record(&self)->Option<Seq<u8>> {
        if self.end is Eof && self.bytes.len()<=MAX_INPUT && vstd::utf8::valid_utf8(self.bytes)
            && 0<self.tokens<=MAX_TOKENS {
            Some(b"ZNR1"@+offer::word_bytes(self.tokens as u32)+self.bytes)
        }else{None}
    }
}

pub open spec fn read_return<S:Source>(prior:S,later:S,cut:Cut)->bool {
    &&& later.received()==prior.received()+cut.bytes
    &&& later.eof_count()==prior.eof_count()+(if cut.end is Eof {1nat}else{0nat})
    &&& match cut.end {
        End::Eof => cut.bytes.len()<=MAX_INPUT && later.errors()==prior.errors(),
        End::Full => cut.bytes.len()==MAX_INPUT+1 && later.errors()==prior.errors(),
        End::Error => cut.bytes.len()<=MAX_INPUT+1 && later.errors().len()==prior.errors().len()+1
            && later.errors()==prior.errors().push(later.errors().last()),
    }
}

// The same bounded reader and UTF-8 library call used on the CLI source path.
// The numeric word encoder has the existing big-endian contract on all u32s.
pub fn read_encoded<S:Source>(source:&mut S,tokens:usize)->(out:(Option<Vec<u8>>,Ghost<Cut>))
    ensures read_return(*old(source),*final(source),out.1@), out.1@.tokens==tokens,
        out.1@.record()==match out.0{Some(bytes)=>Some(bytes@),None=>None},
{
    let mut storage=vec![0u8;MAX_INPUT+1];
    let read=prompt::read_to_limit(source,&mut storage);
    let ghost bytes=source.received().skip(old(source).received().len() as int);
    match read {
        Err(_) => {
            proof {
                let n=choose|n:int| 0<=n<=storage@.len() && source.received()==old(source).received()+storage@.take(n);
                assert(bytes =~= storage@.take(n));
            }
            (None,Ghost(Cut{bytes,end:End::Error,tokens}))
        },
        Ok(None) => {
            assert(bytes =~= storage@);
            (None,Ghost(Cut{bytes,end:End::Full,tokens}))
        },
        Ok(Some(n)) => {
            assert(bytes =~= storage@.take(n as int));
            let cut=Ghost(Cut{bytes,end:End::Eof,tokens});
            let input=&storage[..n];
            if tokenizer::utf8(input).is_err() || tokens==0 || tokens>MAX_TOKENS {
                return (None,cut);
            }
            let mut body=Vec::with_capacity(8+n);
            body.extend_from_slice(b"ZNR1");
            let mut word=[0u8;4];
            offer::write_word(&mut word,0,tokens as u32);
            assert(word@ =~= word@.subrange(0,4));
            body.extend_from_slice(&word);
            body.extend_from_slice(input);
            assert(body@ =~= b"ZNR1"@+offer::word_bytes(tokens as u32)+bytes);
            (Some(body),cut)
        },
    }
}

pub struct Reader<S:Source> {
    input:S, tokens:usize, events:Ghost<Seq<Cut>>,
}
impl<S:Source> Reader<S> {
    pub closed spec fn source(&self)->S{self.input}
    pub closed spec fn tokens(&self)->usize{self.tokens}
    pub closed spec fn events(&self)->Seq<Cut>{self.events@}
    pub fn new(input:S,tokens:usize)->(v:Self)
        ensures v.source()==input, v.tokens()==tokens, v.events().len()==0,
    {
        Self{input,tokens,events:Ghost(Seq::empty())}
    }
    pub fn read(&mut self)->(r:Option<Vec<u8>>)
        ensures final(self).tokens()==old(self).tokens(),
            final(self).events().len()==old(self).events().len()+1,
            ({
                let last=final(self).events().last();
                &&& final(self).events()==old(self).events().push(last)
                &&& last.tokens==old(self).tokens() && read_return(old(self).source(),final(self).source(),last)
                &&& last.record()==match r{Some(bytes)=>Some(bytes@),None=>None}
            }),
    {
        let (out,Ghost(cut))=read_encoded(&mut self.input,self.tokens);
        proof{self.events=Ghost(self.events@.push(cut));}
        out
    }
}
impl<S:Source> PromptSource for Reader<S> {
    open spec fn returns(&self)->Seq<Option<Seq<u8>>> {
        self.events().map(|_:int,c:Cut| c.record())
    }
    fn finish(&mut self)->(r:Option<Vec<u8>>) {
        let r=self.read();
        assert(self.returns() =~= old(self).returns().push(self.events().last().record()));
        r
    }
}
}
