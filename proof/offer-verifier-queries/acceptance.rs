use crate::offer_verifier_queries as q;

verus! {
fn signing_digest_observed<P:Primitives>(p:&P,protected:&[u8],payload:&[u8],raw:&mut Ghost<Seq<u8>>)->(result:Result<[u8;48],Rejection>)
    ensures match result {Ok(d)=>d==P::sha384(document::signing_bytes(protected@,payload@)),Err(_)=>true},
        result is Ok ==> final(raw)@==document::signing_bytes(protected@,payload@),
{
    let signed=match document::signature_structure(protected,payload) {Some(b)=>b,None=>return Err(Rejection::SigningBytes)};
    let digest=match q::hash_input(p,&signed,raw) {Some(d)=>d,None=>return Err(Rejection::Hash)};
    Ok(digest)
}

fn authenticate_signature_observed<P:Primitives>(p:&P,point:&[u8],protected:&[u8],payload:&[u8],signature:&[u8],log:&mut Ghost<Seq<q::Query>>)
    ->(result:Result<(),Rejection>)
    requires signature@.len()==96,
    ensures result is Ok ==> crate::p384_signature::valid(signature@) && p.signature_valid(point@,P::sha384(document::signing_bytes(protected@,payload@)),signature@),
        ({
            let event=q::query(p,true,q::cose_check(point@,protected@,payload@,signature@));
            &&& q::actual_rows(p,old(log)@) ==> q::actual_rows(p,final(log)@)
            &&& final(log)@==old(log)@ || final(log)@==old(log)@.push(event)
            &&& result is Ok ==> final(log)@==old(log)@.push(event)
            &&& q::all_yes(old(log)@) ==> q::passed_before_last(final(log)@) &&
                (result is Ok ==> q::all_yes(final(log)@))
        }),
{
    let mut raw:Ghost<Seq<u8>>=Ghost(Seq::empty());
    let digest=match signing_digest_observed(p,protected,payload,&mut raw) {Ok(d)=>d,Err(e)=>return Err(e)};
    if !crate::p384_signature::verify_observed(p,point,&digest,signature,raw,Ghost(true),log) {
        proof {
            if q::all_yes(old(log)@) {q::last_answer(old(log)@,log@,
                q::query(p,true,q::cose_check(point@,protected@,payload@,signature@)),false);}
        }
        return Err(Rejection::Signature);
    }
    proof {
        if q::all_yes(old(log)@) {q::last_answer(old(log)@,log@,
            q::query(p,true,q::cose_check(point@,protected@,payload@,signature@)),true);}
    }
    Ok(())
}

pub fn verify_observed<P:Primitives>(p:&P,root:&[u8],bytes:&[u8],now:u64,log:&mut Ghost<Seq<q::Query>>)->(result:Result<Accepted,Rejection>)
    requires old(log)@.len()==0,
    ensures match result {Ok(out)=>authenticated(p,root@,bytes@,now,&out),Err(_)=>true},
        q::attempt(p,root@,bytes@,final(log)@,result is Ok),
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return Err(Rejection::Envelope)};
    let v=match document::parse(e.payload) {Some(v)=>v,None=>return Err(Rejection::Document)};
    if !cose::fresh_timestamp(v.timestamp,now) {return Err(Rejection::Freshness);}
    proof {assert(fresh(v.timestamp,now));}
    let mut used:Ghost<Seq<path::Profile>>=Ghost(Seq::empty());
    proof {assert(parsed(e.payload@,v));}
    let ghost envelope=e;
    let key=match path::verify_observed(p,root,v.certificate,&v.cabundle,now,log,&mut used) {Ok(key)=>key,Err(e)=>{
        proof {if log@.len()>0 {assert(q::identified(p,root@,bytes@,log@,false,envelope,v,used@));}}
        return Err(Rejection::Path(e))
    }};
    if let Err(error)=authenticate_signature_observed(p,key.point(),e.protected,e.payload,e.signature,log) {
        proof {assert(q::identified(p,root@,bytes@,log@,false,e,v,used@));}
        return Err(error);
    }
    let measurement=measurement_digest(p,&v.pcrs);
    let out=accepted(measurement,&v.report_data);
    proof {
        assert(parsed(e.payload@,v));
        assert(cose::original_fields(bytes@,e) && parsed(e.payload@,v) && fresh(v.timestamp,now)
            && path::certified(p,root@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,key.bytes())
            && crate::p384_signature::point_encoding(key.bytes()) && crate::p384_signature::valid(e.signature@)
            && p.signature_valid(key.bytes(),P::sha384(document::signing_bytes(e.protected@,e.payload@)),e.signature@)
            && out.measurement()==P::sha256(measurement_bytes(v.pcrs)) && out.report_data()==v.report_data);
    }
    proof {assert(q::identified(p,root@,bytes@,log@,true,e,v,used@));}
    Ok(out)
}
}
