//! Segment a bounded substring using only sweeps of the original record array.
use super::{Cached, Row, EMPTY, Text, fill};
#[cfg(verus_keep_ghost)]
use super::{good, slice};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::verified_pieces::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub(crate) struct Full<'a> {
    inner:Cached<'a>,
    whole:&'a [Row;261],
    offset:usize,
}
impl<'a> Full<'a> {
    #[verifier::type_invariant]
    spec fn aligned(&self)->bool {
        self.offset+self.inner.spec_bytes().len()<=261 &&
        self.inner.rows@==self.whole@.subrange(self.offset as int,self.offset+self.inner.spec_bytes().len())
    }
    pub(crate) closed spec fn spec_bytes(&self)->Seq<u8> {self.inner.spec_bytes()}
    pub(crate) open spec fn view(&self)->Seq<char> {decode_utf8(self.spec_bytes())}
    pub(crate) fn build(bytes:&'a [u8],n:usize,rows:&'a mut [Row;261])->(v:Self)
        requires bytes.len()==261,n<=261,valid_utf8(bytes@.take(n as int)),
        ensures v.spec_bytes()==bytes@.take(n as int),
    {
        fill(bytes,rows);
        proof {slice(bytes@,rows@,0,n as int);}
        Self{inner:Cached{text:Text::new(&bytes[..n]),rows:&rows[..n]},whole:rows,offset:0}
    }
    pub(crate) fn as_bytes(&self)->(b:&'a [u8])
        ensures b@==self.spec_bytes(),valid_utf8(b@),encode_utf8(self@)==b@,
    {self.inner.as_bytes()}
    pub(crate) open spec fn spec_len(&self)->usize {self.spec_bytes().len() as usize}
    #[verifier::when_used_as_spec(spec_len)]
    pub(crate) fn len(&self)->(n:usize) ensures n==self.spec_bytes().len(), {self.inner.len()}
    pub(crate) fn is_char_boundary(&self,i:usize)->(ok:bool)
        requires i<=self.spec_bytes().len(), ensures ok==is_char_boundary(self.spec_bytes(),i as int),
    {self.inner.is_char_boundary(i)}
    pub(crate) fn split_at(&self,i:usize)->(v:(Self,Self))
        requires i<=self.spec_bytes().len(),is_char_boundary(self.spec_bytes(),i as int),
        ensures v.0.spec_bytes()==self.spec_bytes().take(i as int),v.1.spec_bytes()==self.spec_bytes().skip(i as int),
    {
        proof {
            use_type_invariant(self);use_type_invariant(&self.inner);
            slice(self.spec_bytes(),self.inner.rows@,0,i as int);
            slice(self.spec_bytes(),self.inner.rows@,i as int,self.inner.rows@.len() as int);
        }
        let (a,b)=self.inner.text.split_at(i);
        let off=self.offset+i;
        let n=self.inner.len();
        let left=&self.whole[self.offset..off];
        let right=&self.whole[off..self.offset+n];
        assert(left@ =~= self.inner.rows@.take(i as int));
        assert(right@ =~= self.inner.rows@.skip(i as int));
        (Self{inner:Cached{text:a,rows:left},whole:self.whole,offset:self.offset},
         Self{inner:Cached{text:b,rows:right},whole:self.whole,offset:off})
    }
    proof fn row_at(&self,k:nat)
        requires k<self@.len(), self.aligned(), self.inner.aligned(), valid_utf8(self.spec_bytes()),
        ensures self.whole@[self.offset+prefix_bytes(self@,k as int)].agrees(self@[k as int]),
            1<=encode_scalar(self@[k as int] as u32).len()<=4,
    {
        let b=self.spec_bytes();
        decode_utf8_encode_utf8(b);
        prefix_properties(self@,k as int);
        prefix_next(self@,k as int);
        scalar_width(self@[k as int]);
        let i=prefix_bytes(self@,k as int) as int;
        let z=prefix_bytes(self@,k as int+1) as int;
        let chars=self@.take(k as int);
        assert(self@.take(k as int+1) =~= chars.push(self@[k as int]));
        encode_utf8_push(chars,self@[k as int]);
        assert(self@ =~= self@.take(k as int+1)+self@.skip(k as int+1));
        encode_utf8_concat(self@.take(k as int+1),self@.skip(k as int+1));
        let seg=b.subrange(i,z);
        assert(seg =~= encode_scalar(self@[k as int] as u32));
        let singleton=seq![self@[k as int]];
        encode_utf8_first_scalar(singleton);
        encode_utf8_push(Seq::empty(),self@[k as int]);
        assert(singleton =~= Seq::<char>::empty().push(self@[k as int]));
        assert(encode_utf8(singleton) =~= seg);
        assert(good(self.inner.rows@[i],seg));
        assert(self.whole@[self.offset+i]==self.inner.rows@[i]);
    }
}
#[inline(always)]
fn pick(t:bool,a:usize,b:usize)->(n:usize)
    ensures n==if t {a} else {b},
{
    let mask=core::hint::black_box(0u64.wrapping_sub(t as u64));
    assert(mask==if t {u64::MAX} else {0u64});
    let a=a as u64; let b=b as u64;
    let n=b ^ ((a ^ b)&mask);
    assert(n==if t {a} else {b}) by(bit_vector)
        requires n==b ^ ((a ^ b)&mask),mask==if t {u64::MAX} else {0u64};
    n as usize
}

#[inline(never)]
fn scan(t:Full,start:usize,kind:u8)->(out:(usize,usize,usize,usize))
    requires start<=t@.len(),
    ensures start<=out.0<=t@.len(),out.0==scan_end(t@,start as int,kind),
        out.1==prefix_bytes(t@,out.0 as int),out.1<=t.spec_bytes().len(),
        out.2==if out.0>start {prefix_bytes(t@,out.0 as int-1)} else {0},
        out.3==last_newline(t@,start as int,out.0 as int),
{
    let n=t.len();
    let _=t.as_bytes();
    let mut j=0usize;
    let mut count=0usize;
    let mut used=0usize;
    let mut previous=0usize;
    let mut last=0usize;
    proof {use_type_invariant(&t);use_type_invariant(&t.inner);reveal(last_newline);}
    while j<261
        invariant t.aligned(),t.inner.aligned(),valid_utf8(t.spec_bytes()),j<=261,start<=t@.len(),count<=t@.len(),
            n==t.spec_bytes().len(),t.offset+n<=261,t.spec_bytes()==encode_utf8(t@),
            used==prefix_bytes(t@,count as int),count<=used<=n,
            count>=start ==> scan_end(t@,start as int,kind)==scan_end(t@,count as int,kind),
            j>t.offset+used && used<n ==> count>=start && count==scan_end(t@,start as int,kind),
            previous==if count>start {prefix_bytes(t@,count as int-1)} else {0},
            last==last_newline(t@,start as int,count as int),
        decreases 261-j,
    {
        let row=t.whole[j];
        let ready=(j==t.offset+used)&(used<n);
        let accept=row.accepts(kind);
        let after=count>=start;
        let advance=ready & ((!after)|accept);
        proof {
            prefix_properties(t@,count as int);
            if ready {
                t.row_at(count as nat);
                prefix_next(t@,count as int);
                prefix_properties(t@,count as int+1);
                reveal(scan_end);reveal(last_newline);
            }
        }
        previous=pick(advance & after,used,previous);
        used+=pick(advance,row.width as usize,0);
        last=pick(advance & after & ((row.cp==10)|(row.cp==13)),used,last);
        count+=advance as usize;
        j+=1;
    }
    proof {prefix_properties(t@,count as int);reveal(scan_end);}
    (count,used,previous,last)
}
}

verus! {
#[inline(always)]
fn choose_row(t:bool,a:Row,b:Row)->(r:Row)
    ensures r==if t {a} else {b},
{
    Row{cp:pick(t,a.cp as usize,b.cp as usize) as u32,
        width:pick(t,a.width as usize,b.width as usize) as u8,
        number:(t & a.number)|(!t & b.number),letter:(t & a.letter)|(!t & b.letter),
        space:(t & a.space)|(!t & b.space)}
}

impl<'a> Full<'a> {
    #[inline(never)]
    fn at(&self,relative:usize)->(r:Row)
        requires relative<=261,
        ensures r==if relative<self.spec_bytes().len() {self.whole@[self.offset+relative]} else {EMPTY},
    {
        proof {use_type_invariant(self);}
        let target=self.offset+relative;
        let live=relative<self.len();
        let mut r=EMPTY;
        let mut i=0usize;
        while i<261
            invariant i<=261, target==self.offset+relative,live==(relative<self.spec_bytes().len()),
                self.offset+self.spec_bytes().len()<=261,
                r==if live && target<i {self.whole@[target as int]} else {EMPTY},
            decreases 261-i,
        {
            r=choose_row(core::hint::black_box(live) & (i==target),self.whole[i],r);
            i+=1;
        }
        r
    }
    pub(crate) fn head(&self)->(r:Row)
        requires self.spec_bytes().len()>0,
        ensures self@.len()>0,r.agrees(self@[0]),
    {
        let _=self.as_bytes();
        proof {use_type_invariant(self);use_type_invariant(&self.inner);
            decode_utf8_first_scalar(self.spec_bytes());
            self.row_at(0);assert(self@.take(0) =~= Seq::<char>::empty());}
        self.at(0)
    }
    pub(crate) fn first(&self)->(out:(u32,usize))
        requires self.spec_bytes().len()>0,
        ensures self@.len()>0,out.0==self@[0] as u32,out.1==encode_scalar(out.0).len(),
    { let r=self.head(); (r.cp,r.width as usize) }
}

fn lower(cp:u32)->(v:u32)
    requires is_scalar(cp),
    ensures v==crate::tokenizer::verified_pieces::lower(cp as char) as u32,
{ pick((65<=cp)&(cp<=90),cp as usize+32,cp as usize) as u32 }

#[inline(never)]
pub(crate) fn length(t:Full)->(out:usize)
    requires t.spec_bytes().len()>0,
    ensures 0<out<=t.spec_bytes().len(),out==piece_model(t.spec_bytes()),
        is_char_boundary(t.spec_bytes(),out as int),
{
    let _=t.as_bytes();
    let n=t.len();
    let a=t.head();
    let aw=a.width as usize;
    proof {
        use_type_invariant(&t);use_type_invariant(&t.inner);
        prefix_properties(t@,1);prefix_next(t@,0);
        assert(t@.take(0) =~= Seq::<char>::empty());
        if t@.len()>1 {t.row_at(1);}
    }
    let b=t.at(aw);
    let bw=b.width as usize;
    proof {
        if t@.len()>1 {prefix_properties(t@,2);prefix_next(t@,1);}
        if t@.len()>2 {t.row_at(2);}
    }
    let c=t.at(aw+bw);
    let s=lower(b.cp);
    let v=lower(c.cp);
    let two=(a.cp==39)&((s==115)|(s==116)|(s==109)|(s==100)|(b.cp==383));
    let three=(a.cp==39)&((((s==114)|(s==118))&(v==101))|((s==108)&(v==108)));
    let start=((a.cp!=13)&(a.cp!=10)&!a.letter&!a.number) as usize;
    let letters=scan(t,start,0);
    let pstart=(a.cp==32) as usize;
    let punct=scan(t,pstart,1);
    let lines=scan(t,punct.0,2);
    let spaces=scan(t,0,3);
    let whitespace=pick((spaces.1<n)&(spaces.0>1),spaces.2,spaces.1);
    let base=pick(spaces.3>0,spaces.3,pick(spaces.0>0,whitespace,aw));
    let ordinary=pick(letters.0>start,letters.1,pick(a.number,aw,pick(punct.0>pstart,lines.1,base)));
    proof {
        prefix_properties(t@,letters.0 as int);
        prefix_properties(t@,lines.0 as int);
        prefix_properties(t@,spaces.0 as int);
        if spaces.0>1 {prefix_properties(t@,spaces.0 as int-1);}
        last_newline_properties(t@,0,spaces.0 as int);
        if three {
            lower_ascii_width(t@[1]);lower_ascii_width(t@[2]);
            prefix_properties(t@,3);prefix_next(t@,2);
        }
    }
    pick(two,aw+bw,pick(three,3,ordinary))
}
}
