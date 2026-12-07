use crate::online_signing_adapter as online;

verus! {
// This body is compared to the production scalar filter and primitive guard.
// It runs under *arbitrary* callback behavior, independent of alignment.
pub fn dispatch_online<K:online::Normalizer,O:online::RawOracle>(port:&mut online::Port<K,O>,
        point:&[u8],raw:&[u8],signature:&[u8],cose:Ghost<bool>)->(answer:bool)
    requires old(port).oracle.pending() is None,0<=old(port).charged()<online::cap(cose@),raw.len()<=online::message_cap(cose@),
    ensures online::dispatched::<K>(old(port).oracle.history(),final(port).oracle.history(),point@,raw@,signature@,answer),
        final(port).base==old(port).base,final(port).oracle.pending() is None, ({
        let row=online::Exchange{key:K::identity(point@),message:raw@,signature:signature@,answer};
        &&& if valid(signature@) {
            final(port).oracle.history()==old(port).oracle.history().push(row) && O::possible(row)
        } else {
            !answer && final(port).oracle.history()==old(port).oracle.history()
        }
    }),
{
    let (r,s)=match components(signature) {Some(pair)=>pair,None=>return false};
    in_range(r) && in_range(s) && port.submit(point,raw,signature,cose)
}

pub fn verify_online<P:Primitives,K:online::Normalizer,O:online::RawOracle>(p:&P,
        point:&[u8],digest:&[u8;48],signature:&[u8],bytes:&[u8],raw:Ghost<Seq<u8>>,cose:Ghost<bool>,
        log:&mut Ghost<Seq<q::Query>>,port:&mut online::Port<K,O>)->(ok:bool)
    requires point_encoding(point@),old(log)@.len()<online::cap(cose@),bytes.len()<=online::message_cap(cose@),
        *digest==P::sha384(raw@),bytes@==raw@,old(port).joined(old(log)@),online::aligned::<P,K,O>(p),
    ensures ok==(valid(signature@) && p.signature_valid(point@,*digest,signature@)),
        q::actual_rows(p,old(log)@) ==> q::actual_rows(p,final(log)@),
        final(log)@==(if valid(signature@) {
            old(log)@.push(q::query(p,cose@,Check{key:point@,message:raw@,signature:signature@}))
        } else {old(log)@}),
        final(port).base==old(port).base,final(port).joined(final(log)@),
{
    let answer=dispatch_online(port,point,bytes,signature,cose);
    proof {
        if valid(signature@) {
            let exchange=online::Exchange{key:K::identity(point@),message:raw@,signature:signature@,answer};
            assert(O::possible(exchange));
            assert(online::agrees_here::<P,K>(p,point@,exchange));
            let row=q::Query{cose:cose@,check:Check{key:point@,message:raw@,signature:signature@},digest:*digest,answer};
            if q::actual_rows(p,log@) {q::returned(p,log@,row);}
            online::append::<K>(port.base@,log@,row);
            *log=Ghost(log@.push(row));
        }
    }
    answer
}
}
