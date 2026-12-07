verus! {
pub open spec fn child_at(x:PathInputs,i:int)->Seq<u8> {
    if i+1==x.2.len() {x.1} else {x.2[i+1]}
}
pub open spec fn edge_inputs(b:Seq<u8>,i:int,key:Seq<u8>,msg:Seq<u8>,s:Seq<u8>)->bool {
    exists|x:PathInputs| #[trigger] encoded_path(b,x) && 0<=i<x.2.len()
        && cert::encoded_key(x.2[i],key) && cert::signed_certificate(child_at(x,i),msg,s)
}
pub open spec fn checked_edge<P:att::Primitives>(p:&P,b:Seq<u8>,i:int)->bool {
    exists|k:Seq<u8>,m:Seq<u8>,s:Seq<u8>| #[trigger] edge_inputs(b,i,k,m,s) && sig::valid(s)
        && p.signature_valid(k,P::sha384(m),s)
}
pub open spec fn edge_exists(b:Seq<u8>,i:int)->bool {
    exists|x:PathInputs| #[trigger] encoded_path(b,x) && 0<=i<x.2.len()
}
proof fn accepted_edge<P:att::Primitives>(p:&P,root:Seq<u8>,b:Seq<u8>,t:u64,out:&att::Accepted,
    x:PathInputs,i:int)
    requires att::authenticated(p,root,b,t,out),encoded_path(b,x),0<=i<x.2.len(),
        forall|y:PathInputs| #[trigger] encoded_path(b,y) ==> x==y,
    ensures checked_edge(p,b,i),
{
    let (e,v,k)=choose|e:cose::Envelope,v:doc::ParsedClaims,k:Seq<u8>|
        #[trigger] cose::original_fields(b,e) && #[trigger] att::parsed(e.payload@,v)
        && #[trigger] sig::point_encoding(k)
        && cert::certified(p,root,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),t,k);
    assert(encoded_path(b,doc::path_input(v)));
    assert(v.cabundle@.map(|i:int,b:&[u8]| b@) =~= x.2);
    let (ps,lp)=choose|ps:Seq<cert::Profile>,lp:cert::Profile|
        #[trigger] cert::chain_profiles(p,root,x.2,t,ps) && #[trigger] cert::certificate_profile(x.1,lp)
        && cert::link(p,x.2.last(),ps.last(),x.1,lp);
    let cp=if i+1==x.2.len() {lp} else {ps[i+1]};
    let d=child_at(x,i);
    assert(cert::link(p,x.2[i],ps[i],d,cp));
    cert::profile_key(x.2[i],ps[i]);
    cert::profile_signature(d,cp);
    assert(edge_inputs(b,i,cert::point_bytes(x.2[i],ps[i]),cert::tbs_bytes(d,cp),cp.signature@));
}

pub proof fn transfer_edge<P:att::Primitives,Q:att::Primitives>(replay:&P,live:&Q,b:Seq<u8>,x:PathInputs,i:int)
    requires encoded_path(b,x),0<=i<x.2.len(),forall|y:PathInputs| #[trigger] encoded_path(b,y) ==> x==y,
        !checked_edge(replay,b,i),
        forall|k:Seq<u8>,m:Seq<u8>,s:Seq<u8>| #[trigger] edge_inputs(b,i,k,m,s) && sig::valid(s)
            && live.signature_valid(k,Q::sha384(m),s) ==> replay.signature_valid(k,P::sha384(m),s),
    ensures ruled_out(live,b),
{
    assert forall|root:Seq<u8>,t:u64,out:att::Accepted| !#[trigger] att::authenticated(live,root,b,t,&out) by {
        if att::authenticated(live,root,b,t,&out) {
            accepted_edge(live,root,b,t,&out,x,i);
            let (k,m,s)=choose|k:Seq<u8>,m:Seq<u8>,s:Seq<u8>| #[trigger] edge_inputs(b,i,k,m,s)
                && sig::valid(s) && live.signature_valid(k,Q::sha384(m),s);
            assert(checked_edge(replay,b,i));
        }
    }
}

// A bundle of length n has n links, ending with the last CA signing the
// separate leaf. A nonexistent index supplies no negative evidence.
pub fn certificate_link<P:att::Primitives>(p:&P,bytes:&[u8],index:usize)->(out:Option<bool>)
    ensures out==Some(false) ==> ruled_out(p,bytes@) && !checked_edge(p,bytes@,index as int),
        out==Some(true) ==> checked_edge(p,bytes@,index as int),
        !edge_exists(bytes@,index as int) ==> out is None,
{
    let v=match public_chain(bytes) {Some(v)=>v,None=>return None};
    if index>=v.cabundle.len() {return None;}
    let ghost x=doc::path_input(v);
    let child=if index+1==v.cabundle.len() {v.certificate} else {v.cabundle[index+1]};
    let parent=v.cabundle[index];
    assert(parent@==x.2[index as int] && child@==child_at(x,index as int));
    let key=cert::public_key(parent);
    let pair=cert::certificate_operands(child);
    let ok=match (key,pair) {
        (Some(key),Some((msg,s)))=>{
            let digest=match p.hash384(msg) {Some(d)=>d,None=>return None};
            let yes=sig::verify(p,key,&digest,&s);
            assert(edge_inputs(bytes@,index as int,key@,msg@,s@));
            yes
        },
        _=>false,
    };
    proof {
        if !ok {
            assert(!checked_edge(p,bytes@,index as int));
            transfer_edge(p,p,bytes@,x,index as int);
        }
    }
    Some(ok)
}
}
