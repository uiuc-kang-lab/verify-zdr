// Included alongside the source receipt observation in the verification driver.
// A returned read has consumed one header prefix and, for an admitted full
// header, one payload prefix. Neither prefix needs to come from an honest peer.
pub proof fn returned_bytes(before:Seq<u8>,digest:Seq<u8>,header:Seq<u8>,body:Seq<u8>,buf:Seq<u8>)
    requires digest.len()==32,header.len()<=4,buf.len()==32,body.len()<=32,
        body==buf.take(body.len() as int),
        ({
            let n=offer::word(header,0);
            if header.len()==4 && 1<=n<=32 {body.len()<=n} else {body.len()==0}
        }),
    ensures observation(before,before+(header+body),digest,
        header.len()==4 && offer::word(header,0)==32 && body.len()==32 && buf==digest),
{
    let delta=header+body;
    let n=offer::word(header,0);
    if header.len()<4 {
        assert(effects::frame_read(Err(effects::Error::Io),delta,buf,32));
        observe(before,before+delta,digest,Err(effects::Error::Io),buf);
    } else {
        assert(offer::word(delta,0)==n);
        if n==0 || n>32 {
            assert(effects::frame_read(Err(effects::Error::Protocol),delta,buf,32));
            observe(before,before+delta,digest,Err(effects::Error::Protocol),buf);
        } else if body.len()<n {
            assert(delta.skip(4) =~= body);
            assert(effects::frame_read(Err(effects::Error::Io),delta,buf,32));
            observe(before,before+delta,digest,Err(effects::Error::Io),buf);
        } else {
            offer::canonical_word(header,n as u32);
            assert(effects::frame_read(Ok(n as usize),delta,buf,32));
            observe(before,before+delta,digest,Ok(n as usize),buf);
        }
    }
}

pub proof fn returned_prefix(before:Seq<u8>,digest:Seq<u8>,written:int,forwarded:int,read:int)
    requires digest.len()==32,0<=read<=forwarded<=written<=36,
    ensures ({
        let wire=effects::frame(digest);
        let delta=wire.take(written).take(forwarded).take(read);
        &&& observation(before,before+delta,digest,read==36)
        &&& read==36 ==> forwarded==36 && written==36
        &&& forwarded<36 ==> !((delta==wire))
    })
{
    let wire=effects::frame(digest);
    let delta=wire.take(written).take(forwarded).take(read);
    assert(delta =~= wire.take(read));
    let k=if read>=4 {read-4}else{0};
    let buf=digest.take(k)+Seq::new((32-k) as nat,|_:int|0u8);
    if read==36 {
        assert(buf =~= digest);
        assert(delta =~= effects::frame(buf.take(32)));
        assert(effects::frame_read(Ok(32usize),delta,buf,32));
        observe(before,before+delta,digest,Ok(32usize),buf);
    } else {
        if read>=4 {
            assert(delta.take(4) =~= offer::word_bytes(32u32));
            assert(offer::word_bytes(32u32) =~= seq![0u8,0u8,0u8,32u8]) by(compute);
            assert forall|i:int| 0<=i<4 implies #[trigger] delta[i]==offer::word_bytes(32u32)[i] by {
                assert(delta.take(4)[i]==delta[i]);
            }
            assert(offer::word(delta,0)==32);
            assert(delta.skip(4) =~= buf.take(k));
        }
        assert(effects::frame_read(Err(effects::Error::Io),delta,buf,32));
        observe(before,before+delta,digest,Err(effects::Error::Io),buf);
    }
}

// The two experiments hash their own response ciphertexts. On honest FIFO
// receipt prefixes the decision at a returned cut depends only on completion.
pub proof fn paired_return(left:Seq<u8>,right:Seq<u8>,left_read:int,right_read:int)
    requires left.len()==32,right.len()==32,0<=left_read<=36,0<=right_read<=36,
    ensures ({
        let l=effects::frame(left);let r=effects::frame(right);
        (l.take(left_read)==l) != (r.take(right_read)==r)
            <==> ((left_read==36) != (right_read==36))
    })
{
    returned_prefix(Seq::empty(),left,36,36,left_read);
    returned_prefix(Seq::empty(),right,36,36,right_read);
    assert(effects::frame(left).take(36) =~= effects::frame(left));
    assert(effects::frame(right).take(36) =~= effects::frame(right));
}
