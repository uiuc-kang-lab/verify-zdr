// Included in operations.rs only for the opt-in full-capacity unpacker.
#[inline(never)]
fn padding_valid(payload: &[u8], n: usize) -> (ok: bool)
    ensures ok == (forall|i:int| n <= i < payload.len() ==> #[trigger] payload@[i] == 0),
{
    let mut i = 0usize;
    let mut ok = true;
    while i < payload.len()
        invariant i <= payload.len(),
            ok == (forall|j:int| n <= j < i ==> #[trigger] payload@[j] == 0),
        decreases payload.len() - i,
    {
        let byte = core::hint::black_box(payload[i]);
        ok = ok & ((i < n) | (byte == 0));
        i += 1;
    }
    ok
}

#[inline(never)]
fn fixed_header_valid(k: &Kind, cap: u32, payload: &[u8], n: usize) -> (ok: bool)
    requires 1 <= cap <= 61440, payload.len() == codec::overhead(resp(*k)) + cap,
    ensures ok == (n <= payload.len() && valid(*k, cap, payload@.take(n as int))),
{
    let fits = n <= payload.len();
    match k {
        Kind::Request => {
            proof { if 9 <= n <= payload.len() { assert(payload@.take(n as int)[0] == payload@[0]); } }
            fits & (n >= records::REQUEST_HEADER) & (payload[0] == 1)
        },
        Kind::Response(id) => {
            let mut i = 0usize;
            let mut same = true;
            while i < 8
                invariant i <= 8, payload.len() == 10 + cap, 1 <= cap <= 61440,
                    same == (forall|j:int| 0 <= j < i ==> #[trigger] payload@[j+1] == id@[j]),
                decreases 8 - i,
            {
                same = same & (payload[1+i] == id[i]);
                i += 1;
            }
            proof {
                if 10 <= n <= payload.len() {
                    let r = payload@.take(n as int);
                    assert(r.len() == n && r[0] == payload@[0] && r[9] == payload@[9]);
                    assert(same == (forall|j:int| 0 <= j < 8 ==> #[trigger] r[j+1] == id@[j])) by {
                        if !same {
                            let j = choose|j:int| 0 <= j < 8 && payload@[j+1] != id@[j];
                            assert(r[j+1] == payload@[j+1]);
                        }
                    }
                }
            }
            let status = payload[9];
            fits & (n >= records::RESPONSE_HEADER) & same & (payload[0] == 2)
                & (status <= 3) & ((status == 0) | (n == records::RESPONSE_HEADER))
        },
    }
}

#[inline(never)]
fn copy_payload(payload: &[u8], dest: &mut [u8], n: usize, valid: bool)
    requires payload.len() <= old(dest).len(), zero(old(dest)@),
    ensures final(dest).len() == old(dest).len(),
        forall|j:int| 0 <= j < final(dest).len() ==> #[trigger] final(dest)@[j] ==
            if valid && j < n && j < payload.len() { payload@[j] } else { 0u8 },
{
    let mut i = 0usize;
    while i < payload.len()
        invariant i <= payload.len() <= dest.len(), dest.len() == old(dest).len(),
            forall|j:int| 0 <= j < dest.len() ==> #[trigger] dest@[j] ==
                if valid && j < n && j < i { payload@[j] } else { 0u8 },
        decreases payload.len() - i,
    {
        let take = valid & (i < n);
        let mask = core::hint::black_box(0u8.wrapping_sub(take as u8));
        let byte = payload[i];
        dest[i] = byte & mask;
        assert((byte & mask) == if take { byte } else { 0u8 }) by(bit_vector)
            requires mask == if take { 255u8 } else { 0u8 };
        i += 1;
    }
}

#[inline(never)]
fn unpack(k:&Kind,cap:u32,b:&[u8],dest:&mut[u8])->(n:Option<usize>)
    requires 1<=cap<=61440,b.len()==plain(*k,cap),old(dest).len()+4>=b.len(),zero(old(dest)@),
    ensures forall|r:Seq<u8>| #[trigger] codec::formatted(b@,r,cap,resp(*k)) && valid(*k,cap,r) ==>
            n.is_some() && n.unwrap()==r.len() && final(dest)@.take(n.unwrap() as int)==r,
        match n {
        Some(l)=>l<=final(dest).len() && valid(*k,cap,final(dest)@.take(l as int)) &&
            codec::formatted(b@,final(dest)@.take(l as int),cap,resp(*k)) && zero(final(dest)@.skip(l as int)),
        None=>final(dest)@==old(dest)@,
    },
{
    let n = offer::read_word(b,0) as usize;
    let payload = &b[4..];
    let header = fixed_header_valid(k, cap, payload, n);
    let padding = padding_valid(payload, n);
    let accepted = header & padding;
    copy_payload(payload, dest, n, accepted);
    proof {
        assert forall|r:Seq<u8>| #[trigger] codec::formatted(b@,r,cap,resp(*k)) && valid(*k,cap,r)
            implies accepted && n==r.len() && dest@.take(n as int)==r by {
            assert(n==r.len());
            assert(payload@.take(n as int) =~= r);
            assert forall|j:int| n <= j < payload.len() implies #[trigger] payload@[j]==0 by {
                assert(b@[4+j]==0);
            }
            assert(dest@.take(n as int) =~= r);
        }
        if accepted {
            let r=dest@.take(n as int);
            assert(r =~= payload@.take(n as int));
            assert(b@.subrange(4,4+n as int) =~= r);
            assert(b@[0]==0 && b@[1]==0);
            assert forall|j:int| 4+n<=j<b.len() implies #[trigger] b@[j]==0 by {
                assert(payload@[j-4]==0);
            }
            assert(codec::formatted(b@,r,cap,resp(*k)));
            assert forall|j:int| 0<=j<dest@.skip(n as int).len() implies
                #[trigger] dest@.skip(n as int)[j]==0 by { assert(dest@[n+j]==0); }
        } else {
            assert(dest@ =~= old(dest)@);
        }
    }
    if accepted {Some(n)} else {None}
}
