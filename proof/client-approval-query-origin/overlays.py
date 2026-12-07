"""Build executable shadows by retaining staged function bodies and threading ghost outputs."""
import re


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('non-unique source anchor ' + old)
    return text.replace(old, new)


def function(text, signature):
    start = text.index(signature)
    body = text.index('\n{', start) + 1
    depth = 1
    for i in range(body+1, len(text)):
        depth += (text[i] == '{') - (text[i] == '}')
        if depth == 0:
            return text[start:i+1]
    raise ValueError('incomplete function ' + signature)


def signature(text, pre, post):
    spec = text.index('    ensures')
    body = text.index('\n{', spec)
    return text[:spec] + pre + text[spec:body] + '\n' + post + text[body:]


def attach(lib, name, shadows):
    with lib.with_name(name+'.rs').open('a') as stream:
        stream.write('\nuse crate::{client_approval_query_origin as origin,offer_verifier_queries as trace};\n')
        stream.write('verus! {\n' + '\n\n'.join(shadows) + '\n}\n')


def attestation(lib):
    file = lib.with_name('attestation_acceptance.rs')
    text = file.read_text()
    anchor = 'q::attempt(p,root@,bytes@,final(log)@,result is Ok),'
    text = once(text, anchor, anchor + '\n        result matches Ok(ref out) ==> crate::client_approval_query_origin::returned(p,root@,bytes@,now,final(log)@,out),')
    anchor = 'proof {assert(q::identified(p,root@,bytes@,log@,true,e,v,used@));}'
    text = once(text, anchor, '''proof {
        assert(q::identified(p,root@,bytes@,log@,true,e,v,used@));
        assert(crate::client_approval_query_origin::same_document(p,root@,bytes@,now,log@,&out,e,v,used@));
    }''')
    file.write_text(text)


def adapter(lib):
    text = lib.with_name('nitro_client.rs').read_text()
    at = function(text,'pub fn verify_claims_at<')
    at = once(at, 'fn verify_claims_at<', 'fn verify_claims_at_observed<')
    at = once(at,'now:u64)', 'now:u64,log:&mut Ghost<Seq<trace::Query>>)')
    at = signature(at,'    requires old(log)@.len()==0,\n',
        '        result matches Some(c) ==> origin::from_claims(a,root@,bytes@,now,final(log)@,c),')
    at = once(at,'attestation::verify(a,root,bytes,now)','attestation::verify_observed(a,root,bytes,now,log)')
    at = once(at,'assert(maps(&out,claims));','assert(maps(&out,claims));\n        assert(origin::from_claims(a,root@,bytes@,now,log@,claims));')

    clock = function(text, 'pub fn verify_claims<')
    clock = once(clock, 'fn verify_claims<', 'fn verify_claims_observed<')
    clock = once(clock, 'bytes:&[u8])', 'bytes:&[u8],log:&mut Ghost<Seq<trace::Query>>,time:&mut Ghost<u64>)')
    clock = signature(clock,'    requires old(log)@.len()==0,\n',
        '        result matches Some(c) ==> a.clock_result(final(time)@) && origin::from_claims(a,A::trust_root(),bytes@,final(time)@,final(log)@,c),')
    clock = once(clock,'    let result=verify_claims_at(a,a.root(),bytes,now);',
        '    proof {*time=Ghost(now);}\n    let result=verify_claims_at_observed(a,a.root(),bytes,now,log);')
    source_callback = re.search(r'fn verify_evidence\(&mut self,bytes:&\[u8\]\)->Option<client::Claims> \{(.*?)\n    }',text,re.S)
    if not source_callback:
        raise ValueError('missing Attested::verify_evidence')
    callback = '''impl<A:Authority,N:Initiator> Attested<A,N> {
    pub fn verify_evidence_observed(&mut self,bytes:&[u8],log:&mut Ghost<Seq<trace::Query>>,time:&mut Ghost<u64>)->(result:Option<client::Claims>)
        requires old(log)@.len()==0,
        ensures result matches Some(c) ==> authenticated::<A>(bytes@,c) &&
            (exists|t:u64,out:attestation::Accepted| old(self).authority.clock_result(t) &&
                #[trigger] attestation::authenticated(&old(self).authority,A::trust_root(),bytes@,t,&out) && maps(&out,c)),
            result matches Some(c) ==> old(self).authority.clock_result(final(time)@)
                && origin::from_claims(&old(self).authority,A::trust_root(),bytes@,final(time)@,final(log)@,c),
    {''' + once(source_callback[1], 'verify_claims(&self.authority,bytes)', 'verify_claims_observed(&self.authority,bytes,log,time)') + '\n    }\n}'
    attach(lib,'nitro_client',[at,clock,callback])


def approval(lib):
    text = lib.with_name('client.rs').read_text()
    result = function(text, 'pub fn approve<')
    result = once(result, 'fn approve<P: Primitives>(primitives: &mut P',
        'fn approve_observed<A:crate::nitro_client::Authority,N:crate::nitro_client::Initiator>(primitives: &mut crate::nitro_client::Attested<A,N>')
    result = once(result, 'first: &mut [u8;48])','first: &mut [u8;48],log:&mut Ghost<Seq<trace::Query>>,time:&mut Ghost<u64>)')
    result = result.replace('P::Handshake', 'N::Handshake').replace('::<P>', '::<crate::nitro_client::Attested<A,N>>')
    result = result.replace('P::','crate::nitro_client::Attested::<A,N>::')
    result = signature(result,'    requires old(log)@.len()==0,\n',
        '        result matches Some(r) ==> origin::approved::<A,N>(&old(primitives).authority,expected,encoded@,nonce,r.approval(),final(time)@,final(log)@),')
    result = once(result, 'primitives.verify_evidence(offer.evidence)', 'primitives.verify_evidence_observed(offer.evidence,log,time)')
    result = once(result, '    Some(Accepted { state, key: offer.key, binding, deployment: offer.deployment,\n        max_request: offer.max_request, max_response: offer.max_response, claims })',
        '''    let approved=Accepted { state, key: offer.key, binding, deployment: offer.deployment,
        max_request: offer.max_request, max_response: offer.max_response, claims };
    proof {
        origin::bind_approval::<A,N>(&old(primitives).authority,expected,encoded@,nonce,approved.approval(),time@,log@);
    }
    Some(approved)''')
    attach(lib,'client',[result])


def qualification(lib):
    text = lib.with_name('offer_qualification.rs').read_text()
    result = function(text,'pub fn verify_decoded<')
    result = once(result,'fn verify_decoded<','fn verify_decoded_observed<')
    result = once(result,'local_first:&mut[u8;48])','local_first:&mut[u8;48],log:&mut Ghost<Seq<trace::Query>>)')
    result = signature(result,'    requires old(log)@.len()==0,\n',
        '        result matches Some(r) ==> origin::qualified::<P,N>(&authority,&r,raw_offer@,pcrs,deployment,final(log)@),')
    result = once(result,'    let accepted=client::approve(&mut verifier, expected, &challenge, raw_offer, local_first)',
        '    let mut time:Ghost<u64>=Ghost(0);\n    let accepted=client::approve_observed(&mut verifier, expected, &challenge, raw_offer, local_first,log,&mut time)')
    result = once(result,'    Some(receipt)','''    proof {
        let approval=accepted.approval();
        let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
            origin::occurrence::<AtTime<P>,N>(&authority,expected,raw_offer@,&challenge,approval,time@,log@,e,v,ps);
        assert(approval.deployment@ =~= deployment@);
        assert(time@==receipt.verification_time);
        assert(approval.key==receipt.responder_key);
        assert(approval.max_request==receipt.max_request_bytes && approval.max_response==receipt.max_response_bytes);
        let m=P::sha256(att::measurement_bytes(*pcrs));
        let policy=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&m,deployment};
        assert(expected==policy);
        assert(origin::approved::<AtTime<P>,N>(&authority,policy,raw_offer@,&receipt.challenge,approval,receipt.verification_time,log@));
        assert(origin::qualified::<P,N>(&authority,&receipt,raw_offer@,pcrs,deployment,log@));
    }
    Some(receipt)''')
    attach(lib,'offer_qualification',[result])


def array_fills(lib):
    # The same two vstd instances used by proof/attested-client-session. Spell
    # them out for stable checking after specialization of the caller.
    file = lib.with_name('attestation_path.rs')
    text = once(file.read_text(), 'proof {assert(state.seen@ =~=',
        'proof {vstd::array::axiom_spec_array_fill_for_copy_type::<bool,5>(false); assert(state.seen@ =~=')
    text = once(text, 'let mut out=[0u8;48];let mut i=0usize;',
        'let mut out=[0u8;48];let mut i=0usize; proof {vstd::array::axiom_spec_array_fill_for_copy_type::<u8,48>(0u8);}')
    file.write_text(text)


def apply(lib):
    array_fills(lib)
    attestation(lib)
    adapter(lib)
    approval(lib)
    qualification(lib)
