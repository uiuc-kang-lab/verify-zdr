use confined_boundary::{attestation_acceptance as checked,attestation_der as der,attestation_document,attestation_path as path};
use std::cell::RefCell;

fn tlv(tag:u8,content:&[u8])->Vec<u8> {
    let mut out=vec![tag];
    if content.len()<128 {out.push(content.len() as u8);}
    else if content.len()<256 {out.extend([0x81,content.len() as u8]);}
    else {out.extend([0x82,(content.len()/256) as u8,(content.len()%256) as u8]);}
    out.extend(content);out
}
fn usage(bits:&[u8],critical:bool)->Vec<u8> {
    let mut v=tlv(6,&[85,29,15]);
    if critical {v.extend([1,1,255]);}
    v.extend(tlv(4,&tlv(3,bits)));
    tlv(48,&v)
}
fn certificate_with(extensions:&[u8],compressed:bool)->Vec<u8> {
    let alg=tlv(48,&tlv(6,&[42,134,72,206,61,4,3,3]));
    let mut tbs=vec![160,3,2,1,2,2,1,1];
    tbs.extend(&alg);
    tbs.extend([48,0,48,0,48,0]); // Opaque names/validity in this framing fixture.
    let spkialg=tlv(48,&[6,7,42,134,72,206,61,2,1,6,5,43,129,4,0,34]);
    let mut point=vec![0,if compressed {2} else {4}];
    point.extend(vec![7;if compressed {48} else {96}]);
    tbs.extend(tlv(48,&[spkialg,tlv(3,&point)].concat()));
    tbs.extend(tlv(163,&tlv(48,extensions)));
    tlv(48,&[tlv(48,&tbs),alg,tlv(3,&[0,1])].concat())
}
fn certificate()->Vec<u8> {certificate_with(&usage(&[7,128],true),false)}
fn head(major:u8,n:u64)->Vec<u8> {
    if n<24 {vec![major*32+n as u8]} else if n<256 {vec![major*32+24,n as u8]}
    else if n<65536 {vec![major*32+25,(n/256) as u8,n as u8]}
    else {[vec![major*32+27],n.to_be_bytes().to_vec()].concat()}
}
fn string(major:u8,b:&[u8])->Vec<u8> {[head(major,b.len() as u64),b.to_vec()].concat()}
fn evidence(leaf:&[u8],chain:&[u8],timestamp:u64)->Vec<u8> {
    let mut pcrs=vec![0xa3];
    for n in [2,0,1] {pcrs.extend([head(0,n),string(2,&[n as u8+1;48])].concat());}
    let fields=[("module_id",string(3,b"fixture")),("timestamp",head(0,timestamp)),
        ("digest",string(3,b"SHA384")),("pcrs",pcrs),("certificate",string(2,leaf)),
        ("cabundle",[vec![0x81],string(2,chain)].concat()),("user_data",string(2,&[7;32]))];
    let mut payload=vec![0xa7];
    for (name,value) in fields {payload.extend(string(3,name.as_bytes()));payload.extend(value);}
    [vec![0x84],string(2,&[0xa1,1,0x38,0x22]),vec![0xa0],string(2,&payload),string(2,&[9;96])].concat()
}
fn path_certificate(ca:bool)->Vec<u8> {
    let alg=tlv(48,&tlv(6,&[42,134,72,206,61,4,3,3]));
    let mut tbs=vec![160,3,2,1,2,2,1,1];tbs.extend(&alg);
    tbs.extend(tlv(48,b"root"));
    tbs.extend(tlv(48,&[tlv(23,b"700101000000Z"),tlv(23,b"700102000000Z")].concat()));
    tbs.extend(tlv(48,if ca {b"root"} else {b"leaf"}));
    let spkialg=tlv(48,&[6,7,42,134,72,206,61,2,1,6,5,43,129,4,0,34]);
    let point=[vec![0,4],vec![7;96]].concat();tbs.extend(tlv(48,&[spkialg,tlv(3,&point)].concat()));
    let basic=tlv(48,&[tlv(6,&[85,29,19]),vec![1,1,255],tlv(4,&tlv(48,if ca {&[1,1,255]} else {&[]}))].concat());
    let ext=[basic,usage(if ca {&[2,4]} else {&[7,128]},true)].concat();tbs.extend(tlv(163,&tlv(48,&ext)));
    let sig=tlv(48,&[2,1,1,2,1,2]);tlv(48,&[tlv(48,&tbs),alg,tlv(3,&[vec![0],sig].concat())].concat())
}
#[derive(Default)]
struct Primitive {calls:RefCell<Vec<String>>,hash_fail:usize,sig_fail:usize}
fn digest<const N:usize>(bytes:&[u8])->[u8;N] {
    let mut out=[0u8;N];for (i,b) in bytes.iter().enumerate() {out[i%N]=out[i%N].wrapping_add(*b);}out
}
impl path::Primitives for Primitive {
    fn hash384(&self,bytes:&[u8])->Option<[u8;48]> {
        assert!(bytes[0]==48 || bytes.starts_with(b"\x84\x6aSignature1\x44\xa1\x01\x38\x22\x40"));
        let mut calls=self.calls.borrow_mut();calls.push("hash384".into());
        let n=calls.iter().filter(|c|c.as_str()=="hash384").count();
        if self.hash_fail==n {None} else {Some(digest(bytes))}
    }
    fn verify_signature(&self,point:&[u8],hash:&[u8;48],signature:&[u8])->bool {
        assert_eq!(point,[vec![4],vec![7;96]].concat());
        if signature==[9;96] {
            let input=evidence(&path_certificate(false),&path_certificate(true),1000000);
            let e=confined_boundary::attestation_parser::decode(&input).unwrap();
            assert_eq!(*hash,digest::<48>(&attestation_document::signature_structure(e.protected,e.payload).unwrap()));
        } else {let mut expected=[0u8;96];expected[47]=1;expected[95]=2;assert_eq!(signature,expected);}
        let mut calls=self.calls.borrow_mut();calls.push("signature".into());
        let n=calls.iter().filter(|c|c.as_str()=="signature").count();self.sig_fail!=n
    }
}
impl checked::Primitives for Primitive {
    fn hash256(&self,bytes:&[u8])->[u8;32] {
        assert_eq!(bytes,[b"confined-nitro/pcr012/v1\0".to_vec(),vec![1;48],vec![2;48],vec![3;48]].concat());
        self.calls.borrow_mut().push("hash256".into());digest(bytes)
    }
}
#[test]
fn der_complete_framing_rejects_every_truncation_trailing_and_nonminimal_length() {
    let cert=certificate();assert!(der::signing_leaf(&cert));
    for n in 0..cert.len() {assert!(der::decode(&cert[..n]).is_none(),"prefix {n}");}
    let mut extra=cert.clone();extra.push(0);assert!(der::decode(&extra).is_none());
    // A one-byte long form could describe the same content but is not minimal.
    assert!(der::read(&[48,129,1,0],0,48).is_none());
    assert!(der::read(&[48,130,0,128],0,48).is_none());
    assert!(der::read(&[48,128,0,0],0,48).is_none());
    assert!(der::read(&vec![0;1025],0,48).is_none());
}
#[test]
fn leaf_profile_handles_compressed_points_and_rejects_curve_usage_and_algorithm_aliases() {
    assert!(der::signing_leaf(&certificate_with(&usage(&[7,128],false),true)));
    let mut wrong_curve=certificate();
    let at=wrong_curve.windows(7).position(|b|b==[6,5,43,129,4,0,34]).unwrap();
    wrong_curve[at+6]=35;assert!(!der::signing_leaf(&wrong_curve));
    let duplicate=[usage(&[7,128],true),usage(&[7,128],true)].concat();
    assert!(!der::signing_leaf(&certificate_with(&duplicate,false)));
    assert!(!der::signing_leaf(&certificate_with(&[],false)));
    let mut mismatched=certificate();let c=der::decode(&mismatched).unwrap();
    mismatched[c.algorithm.end-1]^=1;assert!(!der::signing_leaf(&mismatched));
    let mut version=certificate();let c=der::decode(&version).unwrap();
    version[c.tbs.content+4]=1;assert!(!der::signing_leaf(&version));
}
#[test]
fn every_key_usage_octet_and_padding_count_is_interpreted_exactly() {
    for bits in 0u16..256 {for unused in 0u8..8 {
        let valid=bits&128!=0 && bits&6==0 && bits%(2*(1<<unused))==1<<unused;
        assert_eq!(der::signing_leaf(&certificate_with(&usage(&[unused,bits as u8],true),false)),valid,"bits {bits}, unused {unused}");
    }}
    assert!(der::signing_leaf(&certificate_with(&usage(&[7,128,128],true),false)));
    assert!(!der::signing_leaf(&certificate_with(&usage(&[7,132,128],true),false)));
}
#[test]
fn accepted_profile_and_every_primitive_input_come_from_one_original_document() {
    let root=path_certificate(true);let bytes=evidence(&path_certificate(false),&root,1000000);let p=Primitive::default();
    let accepted=checked::verify(&p,&root,&bytes,1000).unwrap();let v=accepted.evidence();
    assert_eq!(v.platform,b"aws-nitro-enclaves-v1");assert!(!v.debug);assert!(!v.application_enclave);
    assert_eq!(v.tcb,confined_boundary::policy::Tcb::AwsManaged);assert_eq!(v.binding,&[7;32]);
    assert_eq!(v.measurement,digest::<32>(&checked::measurement_preimage(&[[1;48],[2;48],[3;48]])));
    assert_eq!(*p.calls.borrow(),["hash384","signature","hash384","signature","hash256"]);
}
#[test]
fn every_native_failure_stops_before_later_operations_or_acceptance() {
    let root=path_certificate(true);let bytes=evidence(&path_certificate(false),&root,1000000);
    for (p,reason,last) in [
        (Primitive{hash_fail:1,..Default::default()},checked::Rejection::Path(path::Rejection::Link),"hash384"),
        (Primitive{sig_fail:1,..Default::default()},checked::Rejection::Path(path::Rejection::Link),"signature"),
        (Primitive{hash_fail:2,..Default::default()},checked::Rejection::Hash,"hash384"),
        (Primitive{sig_fail:2,..Default::default()},checked::Rejection::Signature,"signature"),
    ] {
        assert!(matches!(checked::verify(&p,&root,&bytes,1000),Err(e) if e==reason));
        assert_eq!(p.calls.borrow().last().unwrap(),last);
    }
}
#[test]
fn malformed_inputs_fail_before_native_calls_and_leaf_profile_before_signature() {
    let root=path_certificate(true);let cert=path_certificate(false);
    for (bytes,reason) in [
        (vec![],checked::Rejection::Envelope),
        ([vec![0x84],string(2,&[0xa1,1,0x38,0x22]),vec![0xa0],string(2,&[0xa0]),string(2,&[9;96])].concat(),checked::Rejection::Document),
        (evidence(&cert,&root,1),checked::Rejection::Freshness),
        (evidence(&[1],&root,1000000),checked::Rejection::Path(path::Rejection::Profile)),
        (evidence(&cert,&[1],1000000),checked::Rejection::Path(path::Rejection::Root)),
        (evidence(&root,&root,1000000),checked::Rejection::Path(path::Rejection::Leaf)),
    ] {
        let p=Primitive::default();assert!(matches!(checked::verify(&p,&root,&bytes,1000),Err(e) if e==reason));
        assert_eq!(p.calls.borrow().len(),0);
    }
}

#[test]
fn p384_component_bounds_and_native_arguments() {
    use confined_boundary::p384_signature::{verify, ORDER};
    use std::cell::Cell;

    struct Probe<'a> {
        signature: &'a [u8],
        calls: Cell<usize>,
    }
    impl path::Primitives for Probe<'_> {
        fn hash384(&self, _: &[u8]) -> Option<[u8; 48]> {
            unreachable!()
        }
        fn verify_signature(&self, point: &[u8], digest: &[u8; 48], signature: &[u8]) -> bool {
            assert_eq!(point, b"public point");
            assert_eq!(*digest, [7; 48]);
            assert_eq!(signature, self.signature);
            self.calls.set(self.calls.get() + 1);
            true
        }
    }
    let mut one = [0; 48];
    one[47] = 1;
    let mut last = ORDER;
    last[47] -= 1;
    let mut above = ORDER;
    above[47] += 1;
    let cases = [(one, true), (last, true), ([0; 48], false), (ORDER, false),
                 (above, false), ([255; 48], false)];
    for (r, r_ok) in cases {
        for (s, s_ok) in cases {
            let signature = [r, s].concat();
            let probe = Probe { signature: &signature, calls: Cell::new(0) };
            assert_eq!(verify(&probe, b"public point", &[7; 48], &signature), r_ok && s_ok);
            assert_eq!(probe.calls.get(), usize::from(r_ok && s_ok));
        }
    }
    for len in [0, 47, 48, 95, 97, 192] {
        let signature = vec![1; len];
        let probe = Probe { signature: &signature, calls: Cell::new(0) };
        assert!(!verify(&probe, b"public point", &[7; 48], &signature));
        assert_eq!(probe.calls.get(), 0);
    }
}
