use crate::{offer_verifier_queries as q, offer_signing_history::Check};

verus! {
pub fn verify_observed<P:Primitives>(p:&P,point:&[u8],digest:&[u8;48],signature:&[u8],
    raw:Ghost<Seq<u8>>, cose:Ghost<bool>, log:&mut Ghost<Seq<q::Query>>)->(ok:bool)
    requires *digest==P::sha384(raw@),
    ensures ok == (valid(signature@) && p.signature_valid(point@,*digest,signature@)),
        q::actual_rows(p,old(log)@) ==> q::actual_rows(p,final(log)@),
        final(log)@ == (if valid(signature@) {
            old(log)@.push(q::query(p,cose@,Check{key:point@,message:raw@,signature:signature@}))
        } else {old(log)@}),
{
    let (r,s)=match components(signature) {Some(pair)=>pair,None=>return false};
    in_range(r) && in_range(s) && {
        let answer=p.verify_signature(point,digest,signature);
        proof {
            let row=q::Query{cose:cose@,check:Check{key:point@,message:raw@,signature:signature@},
                digest:*digest,answer};
            if q::actual_rows(p,log@) {q::returned(p,log@,row);}
            *log=Ghost(log@.push(row));
        }
        answer
    }
}
}
