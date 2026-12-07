// The length is that of the encoded user body, including ZNR1.
verus! {
pub proof fn request_header(body:u32,ct:Seq<u8>)
    requires 8<=body<=61440, ct.len()==body+25,
    ensures effects::frame(ct).take(2)==seq![0u8,0u8],
        effects::frame(ct).take(4)==confined_boundary::offer::word_bytes((body+25) as u32),
{
    let n=(body+25) as u32;
    assert(n<=61465);
    assert(((n>>24) as u8)==0 && ((n>>16) as u8)==0) by(bit_vector)
        requires n<=61465;
    assert(effects::frame(ct).take(2) =~= seq![0u8,0u8]);
    assert(effects::frame(ct).take(4) =~= confined_boundary::offer::word_bytes(n));
}

// The original client Established::request calls this exact operation.
// Validation of a private input and the outcome of sealing remain its own.
pub fn actual_request_header<T:confined_boundary::composition::Transport>(transport:&mut T,id:&[u8;8],
    body:&[u8],record:&mut[u8],cipher:&mut[u8],maximum:usize)
    ->(r:Result<usize,confined_boundary::composition::Failure>)
    requires 8<=body.len()<=61440,
    ensures r matches Ok(n) ==> n==body.len()+25 && n<=final(cipher).len()
        && effects::frame(final(cipher)@.take(n as int)).take(2)==seq![0u8,0u8]
        && effects::frame(final(cipher)@.take(n as int)).take(4)
            ==confined_boundary::offer::word_bytes((body.len()+25) as u32),
{
    let result=confined_boundary::composition::send_request(transport,id,body,record,cipher,maximum);
    if let Ok(n)=result {
        proof {request_header(body.len() as u32,cipher@.take(n as int));}
    }
    result
}

// Pointwise in the shared public prefix and its own tape. This covers
// withholding the third byte as well as choosing either candidate value.
pub proof fn third_byte_deadline(left:Seq<u8>,right:Seq<u8>,public_guess:Option<u8>)
    requires left.len()==33,right.len()==257,
    ensures effects::frame(left).take(2)==effects::frame(right).take(2),
        effects::frame(left)[2]==0 && effects::frame(right)[2]==1,
        !(public_guess==Some(effects::frame(left)[2]) && public_guess==Some(effects::frame(right)[2])),
{
    request_header(8,left);
    request_header(232,right);
    assert(((33u32>>8) as u8)==0 && ((257u32>>8) as u8)==1) by(bit_vector);
}

pub open spec fn hits(attempts:Seq<Option<u8>>,target:u8)->nat
    decreases attempts.len(),
{
    if attempts.len()==0 {0} else {
        hits(attempts.drop_last(),target) + if attempts.last()==Some(target) {1nat} else {0nat}
    }
}

// For each admitted public tape the hidden bit is flipped fairly afterward.
// Withholding, a wrong byte and stopping before that byte all earn zero.
pub proof fn independent_deadline(tapes:Seq<Option<u8>>)
    ensures hits(tapes,0)+hits(tapes,1)<=tapes.len(),
    decreases tapes.len(),
{
    if tapes.len()>0 {independent_deadline(tapes.drop_last());}
}
}
