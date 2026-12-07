//! Borrow just the valid prefix produced by normalized-byte emission.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;
#[path="byte_slots.rs"] mod byte_slots;

verus! {
#[derive(Clone,Copy)]
pub(crate) struct Text<'a> { bytes:&'a [u8] }

impl<'a> Text<'a> {
    #[verifier::type_invariant]
    spec fn well_formed(&self)->bool { valid_utf8(self.bytes@) }
    pub(crate) closed spec fn spec_bytes(&self)->Seq<u8> { self.bytes@ }
    pub(crate) open spec fn view(&self)->Seq<char> { decode_utf8(self.spec_bytes()) }

    pub(crate) fn new(bytes:&'a [u8])->(v:Self)
        requires valid_utf8(bytes@),
        ensures v.spec_bytes()==bytes@,
    { Self{bytes} }

    pub(crate) fn as_bytes(&self)->(b:&'a [u8])
        ensures b@==self.spec_bytes(), valid_utf8(b@), encode_utf8(self@)==b@,
    {
        proof { use_type_invariant(self); decode_utf8_encode_utf8(self.bytes@); }
        self.bytes
    }

    pub(crate) open spec fn spec_len(&self)->usize { self.spec_bytes().len() as usize }
    #[verifier::when_used_as_spec(spec_len)]
    pub(crate) fn len(&self)->(n:usize) ensures n==self.spec_bytes().len(),
    { self.bytes.len() }

    pub(crate) fn is_char_boundary(&self,i:usize)->(out:bool)
        requires i<=self.spec_bytes().len(),
        ensures out==is_char_boundary(self.spec_bytes(),i as int),
    {
        proof { use_type_invariant(self); is_char_boundary_start_end_of_seq(self.bytes@);
            if 0<i<self.bytes.len() {is_char_boundary_iff_not_is_continuation_byte(self.bytes@,i as int);} }
        i==0 || i==self.bytes.len() || (i<self.bytes.len() && (self.bytes[i]<128 || self.bytes[i]>=192))
    }

    pub(crate) fn split_at(&self,i:usize)->(v:(Self,Self))
        requires i<=self.spec_bytes().len(), is_char_boundary(self.spec_bytes(),i as int),
        ensures v.0.spec_bytes()==self.spec_bytes().take(i as int),
                v.1.spec_bytes()==self.spec_bytes().skip(i as int),
    {
        proof { use_type_invariant(self); valid_utf8_split(self.bytes@,i as int); }
        (Self::new(&self.bytes[..i]),Self::new(&self.bytes[i..]))
    }

    pub(crate) fn first(&self)->(out:(u32,usize))
        requires self.spec_bytes().len()>0,
        ensures self@.len()>0, out.0==self@[0] as u32, out.1==encode_scalar(out.0).len(),
            0<out.1<=self.spec_bytes().len(), is_char_boundary(self.spec_bytes(),out.1 as int),
            decode_utf8(self.spec_bytes().skip(out.1 as int))==self@.drop_first(),
    {
        let b=self.bytes;
        proof {use_type_invariant(self); decode_utf8_first_scalar(b@); decode_utf8_encode_utf8(b@);}
        let a=b[0];
        let n=if a<128 {1usize} else if a<224 {2} else if a<240 {3} else {4};
        assert(n==length_of_first_scalar(b@));
        let window=[a,if n>=2 {b[1]} else {0},if n>=3 {b[2]} else {0},if n>=4 {b[3]} else {0}];
        assert(valid_first_scalar(window@));
        assert(decode_first_scalar(window@)==decode_first_scalar(b@));
        let cp=byte_slots::scalar(window,true);
        proof {
            encode_utf8_first_scalar(self@);
            assert(b@.skip(n as int) =~= pop_first_scalar(b@));
            assert(self@ =~= seq![self@[0]]+decode_utf8(pop_first_scalar(b@)));
            assert(self@.drop_first() =~= decode_utf8(pop_first_scalar(b@)));
            crate::tokenizer::verified_pieces::prefix_properties(self@,1);
            crate::tokenizer::verified_pieces::prefix_next(self@,0);
            assert(self@.take(0) =~= Seq::<char>::empty());
        }
        (cp,n)
    }
}
}
