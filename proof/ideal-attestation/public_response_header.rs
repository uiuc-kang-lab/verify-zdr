// Appended to application_frame.rs, which imports the production offer encoder.
#[path = "../../tee/boundary/src/finite_oracle.rs"]
mod header_law;
verus! {

pub open spec fn response_word(body:u32)->Seq<u8> {
    offer::word_bytes((body+26) as u32)
}
pub open spec fn forced_bytes(cap:u32)->int {
    if cap==0 {4} else if cap<=229 {3} else {2}
}

// Only the approved response limit and the public write cut are inputs.
pub fn fixed_response_prefix(cap:u32,cut:usize)->(bytes:Vec<u8>)
    requires cap<=RESPONSE_BODY,cut<=4,
    ensures bytes@==response_word(0).take(if cut<forced_bytes(cap) {cut as int} else {forced_bytes(cap)}),
{
    let mut bytes=Vec::new();
    if cut>=1 {bytes.push(0);}
    if cut>=2 {bytes.push(0);}
    if cut>=3 && cap<=229 {bytes.push(0);}
    if cut==4 && cap==0 {bytes.push(26);}
    assert(((26u32>>24) as u8)==0 && ((26u32>>16) as u8)==0 && ((26u32>>8) as u8)==0) by(bit_vector);
    assert(bytes@ =~= response_word(0).take(if cut<forced_bytes(cap) {cut as int} else {forced_bytes(cap)}));
    bytes
}

impl FrameWrite {
    pub proof fn fixed_response_header(&self,cap:u32)
        requires self.valid(),self.phase()==Phase::Response,cap<=RESPONSE_BODY,
            self.wire().skip(4).len()<=26+cap,self.cursor()<=forced_bytes(cap),
        ensures self.prefix()==response_word(0).take(self.cursor() as int),
    {
        let payload=self.wire().skip(4);
        let n=payload.len() as u32;
        assert(26<=n<=61466);
        assert(((n>>24) as u8)==0 && ((n>>16) as u8)==0) by(bit_vector) requires n<=61466u32;
        assert(((26u32>>24) as u8)==0 && ((26u32>>16) as u8)==0 && ((26u32>>8) as u8)==0) by(bit_vector);
        if cap<=229 {assert(((n>>8) as u8)==0) by(bit_vector) requires n<=255u32;}
        if cap==0 {assert(n==26);}
        assert(self.wire().take(forced_bytes(cap)) =~= response_word(0).take(forced_bytes(cap)));
        assert(self.prefix() =~= self.wire().take(forced_bytes(cap)).take(self.cursor() as int));
        assert(response_word(0).take(forced_bytes(cap)).take(self.cursor() as int)
            =~= response_word(0).take(self.cursor() as int));
    }
}

// Compare two possible continuations of the same public input and random
// state. None means the scheduler waits. It does not publish the requested byte.
pub proof fn next_byte_ambiguity<X>(coins:header_law::Law<X>,predict:spec_fn(X,Seq<u8>)->Option<u8>,
    left:u32,right:u32,cut:int)
    requires left<=RESPONSE_BODY,right<=RESPONSE_BODY,0<=cut<4,
        response_word(left).take(cut)==response_word(right).take(cut),
        response_word(left)[cut]!=response_word(right)[cut],
    ensures ({
        let l=response_word(left); let r=response_word(right);
        let lm=|x:X| if predict(x,l.take(cut))==Some(l[cut]) {0nat} else {1nat};
        let rm=|x:X| if predict(x,r.take(cut))==Some(r[cut]) {0nat} else {1nat};
        header_law::weight(coins)<=header_law::expectation(coins,lm)+header_law::expectation(coins,rm)
    }),
    decreases coins.len(),
{
    if coins.len()>0 {
        let (x,w)=coins.last();
        let l=response_word(left); let r=response_word(right);
        let lm=|x:X| if predict(x,l.take(cut))==Some(l[cut]) {0nat} else {1nat};
        let rm=|x:X| if predict(x,r.take(cut))==Some(r[cut]) {0nat} else {1nat};
        next_byte_ambiguity(coins.drop_last(),predict,left,right,cut);
        if predict(x,l.take(cut))==Some(l[cut]) {assert(rm(x)==1);} else {assert(lm(x)==1);}
        assert(w<=w*lm(x)+w*rm(x)) by(nonlinear_arith) requires lm(x)+rm(x)>=1;
    }
}

// For every cap allowing more than one length, provide an admitted pair
// that already disagrees at the first unforced byte.
pub proof fn maximal_prefix(cap:u32)
    requires 0<cap<=RESPONSE_BODY,
    ensures ({
        let cut=forced_bytes(cap); let other=if cap<=229 {1u32} else {230u32};
        &&& other<=cap && 0<=cut<4
        &&& response_word(0).take(cut)==response_word(other).take(cut)
        &&& response_word(0)[cut]!=response_word(other)[cut]
    })
{
    assert(((256u32>>24) as u8)==0 && ((256u32>>16) as u8)==0 && ((256u32>>8) as u8)==1 && (256u32 as u8)==0) by(bit_vector);
    assert(((26u32>>24) as u8)==0 && ((26u32>>16) as u8)==0 && ((26u32>>8) as u8)==0) by(bit_vector);
    assert(((27u32>>24) as u8)==0 && ((27u32>>16) as u8)==0 && ((27u32>>8) as u8)==0) by(bit_vector);
    assert(response_word(0)==seq![0u8,0u8,0u8,26u8]);
    assert(response_word(230)==seq![0u8,0u8,1u8,0u8]);
    assert(response_word(1)==seq![0u8,0u8,0u8,27u8]);
    assert(response_word(0).take(2) =~= response_word(230).take(2));
    assert(response_word(0).take(3) =~= response_word(1).take(3));
}
}
