//! Decode and classify a four-byte window at every public normalized-byte offset.
use super::normalized_view::Text;
use crate::tokenizer::{verified_core::word,verified_tables::{LETTERS,NUMBERS,SPACES}};
#[cfg(verus_keep_ghost)]
use crate::tokenizer::{verified_core::range_search,verified_pieces::*};
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
use vstd::prelude::*;
#[path="byte_slots.rs"] mod byte_slots;

verus! {
#[repr(C)]
#[derive(Clone,Copy)]
pub(crate) struct Row {
    pub(crate) cp:u32, pub(crate) width:u8, pub(crate) letter:bool, pub(crate) number:bool, pub(crate) space:bool,
}
pub(crate) const EMPTY:Row=Row{cp:0,width:0,letter:false,number:false,space:false};

#[inline(never)]
fn search(table:&[u8],cp:u32,lo:usize,hi:usize)->(out:bool)
    requires lo<=hi<=table.len()/8,
    ensures out==range_search(table@,cp,lo as int,hi as int),
    decreases hi-lo,
{
    proof {reveal(range_search);}
    if lo==hi {return false;}
    let mid=lo+(hi-lo)/2;
    let low=word(table,2*mid);
    let high=word(table,2*mid+1);
    let left=search(table,cp,lo,mid);
    let right=search(table,cp,mid+1,hi);
    let before=cp<low;
    let after=cp>high;
    (before & left) | (!before & ((!after) | right))
}

impl Row {
    pub(crate) open spec fn agrees(self,c:char)->bool {
        self.cp==c as u32 && self.width==encode_scalar(c as u32).len() &&
        self.letter==letter(c) && self.number==number(c) && self.space==space(c)
    }
    pub(crate) fn accepts(self,kind:u8)->(ok:bool)
        ensures forall|c:char| self.agrees(c) ==> ok==accepted(c,kind),
    {
        if kind==0 {self.letter} else if kind==1 {!self.letter & !self.number & !self.space}
        else if kind==2 {(self.cp==13)|(self.cp==10)} else {self.space}
    }
}

#[inline(never)]
fn classify(window:[u8;4])->(r:Row)
    ensures valid_first_scalar(window@) ==> r.agrees(decode_first_scalar(window@) as char),
{
    let cp=byte_slots::scalar(window,true);
    let width=1+(cp>127) as u8+(cp>2047) as u8+(cp>65535) as u8;
    proof { if valid_first_scalar(window@) {
        let n=length_of_first_scalar(window@);
        let a=window@[0]; let b=window@[1]; let c=window@[2];
        assert(codepoint_width_1(a)<=65535) by(bit_vector);
        assert(codepoint_width_2(a,b)<=65535) by(bit_vector);
        assert(codepoint_width_3(a,b,c)<=65535) by(bit_vector);
        assert(n!=4 ==> cp<=65535);
        assert(is_scalar(cp));
        assert(width==encode_scalar(cp).len());
    } }
    Row{cp,width,letter:search(LETTERS,cp,0,LETTERS.len()/8),
        number:search(NUMBERS,cp,0,NUMBERS.len()/8),space:search(SPACES,cp,0,SPACES.len()/8)}
}

// Mark each complete scalar prefix. The condition also holds on substrings.
spec fn good(row:Row,b:Seq<u8>)->bool {
    valid_first_scalar(b) ==> row.agrees(decode_first_scalar(b) as char)
}
spec fn describes(bytes:Seq<u8>,rows:Seq<Row>)->bool {
    rows.len()==bytes.len() && forall|i:int,z:int| 0<=i<z<=bytes.len() && z<=i+4 ==>
        #[trigger] good(rows[i],bytes.subrange(i,z))
}

#[inline(never)]
fn fill(b:&[u8],rows:&mut [Row;261])
    requires b.len()==261,
    ensures describes(b@,final(rows)@),
{
    let mut i=0usize;
    while i<261
        invariant b.len()==261,i<=261,forall|j:int,z:int| 0<=j<i && j<z<=261 && z<=j+4 ==>
            #[trigger] good(rows@[j],b@.subrange(j,z)),
        decreases 261-i,
    {
        let w=[b[i],if i<260 {b[i+1]} else {0},if i<259 {b[i+2]} else {0},if i<258 {b[i+3]} else {0}];
        let row=classify(w);
        assert forall|z:int| i<z<=261 && z<=i+4 implies good(row,#[trigger] b@.subrange(i as int,z)) by {
            let n=z-i;let s=b@.subrange(i as int,z);
            if valid_first_scalar(s) {
                assert forall|k:int| 0<=k<n implies w@[k]==s[k] by {
                    if k==0 {} else if k==1 {} else if k==2 {} else { assert(k==3); }
                }
                assert(valid_first_scalar(w@));
                assert(decode_first_scalar(w@)==decode_first_scalar(s));
            }
        }
        rows[i]=row;
        i+=1;
    }
}

pub(crate) fn clear(rows:&mut [Row;261])
    ensures forall|i:int| 0<=i<261 ==> #[trigger] final(rows)@[i]==EMPTY,
{
    let mut i=0usize;
    while i<261
        invariant i<=261,forall|j:int| 0<=j<i ==> #[trigger] rows@[j]==EMPTY,
        decreases 261-i,
    {
        rows[i]=EMPTY;
        i+=1;
    }
    core::hint::black_box(&*rows);
}

proof fn slice(bytes:Seq<u8>,rows:Seq<Row>,a:int,z:int)
    requires describes(bytes,rows),0<=a<=z<=bytes.len(),
    ensures describes(bytes.subrange(a,z),rows.subrange(a,z)),
{
    let b=bytes.subrange(a,z);
    let r=rows.subrange(a,z);
    assert forall|i:int,end:int| 0<=i<end<=b.len() && end<=i+4 implies
        #[trigger] good(r[i],b.subrange(i,end)) by {
        let n=end-i;
        assert(b.subrange(i,i+n) =~= bytes.subrange(a+i,a+i+n));
        assert(good(rows[a+i],bytes.subrange(a+i,a+i+n)));
    }
}

#[derive(Clone,Copy)]
pub(crate) struct Cached<'a> { text:Text<'a>,rows:&'a [Row] }
impl<'a> Cached<'a> {
    #[verifier::type_invariant]
    spec fn aligned(&self)->bool { describes(self.text.spec_bytes(),self.rows@) }
    pub(crate) closed spec fn spec_bytes(&self)->Seq<u8> {self.text.spec_bytes()}
    pub(crate) open spec fn view(&self)->Seq<char> {decode_utf8(self.spec_bytes())}
    pub(crate) fn build(bytes:&'a [u8],n:usize,rows:&'a mut [Row;261])->(v:Self)
        requires bytes.len()==261,n<=261,valid_utf8(bytes@.take(n as int)),
        ensures v.spec_bytes()==bytes@.take(n as int),
    {
        fill(bytes,rows);
        proof {slice(bytes@,rows@,0,n as int);}
        Self{text:Text::new(&bytes[..n]),rows:&rows[..n]}
    }
    pub(crate) fn as_bytes(&self)->(b:&'a [u8])
        ensures b@==self.spec_bytes(),valid_utf8(b@),encode_utf8(self@)==b@,
    { self.text.as_bytes() }
    pub(crate) open spec fn spec_len(&self)->usize {self.spec_bytes().len() as usize}
    #[verifier::when_used_as_spec(spec_len)]
    pub(crate) fn len(&self)->(n:usize) ensures n==self.spec_bytes().len(), {self.text.len()}
    pub(crate) fn is_char_boundary(&self,i:usize)->(ok:bool)
        requires i<=self.spec_bytes().len(),
        ensures ok==is_char_boundary(self.spec_bytes(),i as int),
    {self.text.is_char_boundary(i)}
    pub(crate) fn split_at(&self,i:usize)->(v:(Self,Self))
        requires i<=self.spec_bytes().len(),is_char_boundary(self.spec_bytes(),i as int),
        ensures v.0.spec_bytes()==self.spec_bytes().take(i as int),v.1.spec_bytes()==self.spec_bytes().skip(i as int),
    {
        proof {
            use_type_invariant(self);
            slice(self.spec_bytes(),self.rows@,0,i as int);
            slice(self.spec_bytes(),self.rows@,i as int,self.rows@.len() as int);
        }
        let (a,b)=self.text.split_at(i);
        (Self{text:a,rows:&self.rows[..i]},Self{text:b,rows:&self.rows[i..]})
    }
    pub(crate) fn head(&self)->(r:Row)
        requires self.spec_bytes().len()>0,
        ensures self@.len()>0,r.agrees(self@[0]),
    {
        let b=self.text.as_bytes();
        proof {
            use_type_invariant(self);
            decode_utf8_first_scalar(b@);
            let n=length_of_first_scalar(b@);
            assert(1<=n<=4 && n<=b.len());
            let s=b@.subrange(0,n as int);
            assert(valid_first_scalar(s));
            assert(good(self.rows@[0],s));
            assert(decode_first_scalar(s)==decode_first_scalar(b@));
        }
        self.rows[0]
    }
    pub(crate) fn first(&self)->(out:(u32,usize))
        requires self.spec_bytes().len()>0,
        ensures self@.len()>0,out.0==self@[0] as u32,out.1==encode_scalar(out.0).len(),
            0<out.1<=self.spec_bytes().len(),is_char_boundary(self.spec_bytes(),out.1 as int),
            decode_utf8(self.spec_bytes().skip(out.1 as int))==self@.drop_first(),
    {
        let r=self.head();
        let _=self.text.as_bytes();
        proof {
            let b=self.spec_bytes();
            decode_utf8_first_scalar(b); encode_utf8_first_scalar(self@);
            assert(b.skip(r.width as int) =~= pop_first_scalar(b));
            assert(self@ =~= seq![self@[0]]+decode_utf8(pop_first_scalar(b)));
            assert(self@.drop_first() =~= decode_utf8(pop_first_scalar(b)));
            prefix_properties(self@,1); prefix_next(self@,0);
            assert(self@.take(0) =~= Seq::<char>::empty());
        }
        (r.cp,r.width as usize)
    }
}
}
