// Runtime main compiled with the parent's unchanged public-channel fixture and
// production SHA-384/OpenSSL verification methods. All signing reports are test inputs.
fn port<'a>(refuse: Option<usize>, slots: &'a mut [Slot], arena: &'a mut [u8]) -> CanonicalPort<'a,Channel> {
    canonical(Channel {refuse,..Channel::default()},slots,arena)
}

fn main() {
    let wire=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let root=std::fs::read(std::env::args().nth(2).unwrap()).unwrap();
    let env=cose::decode(&wire).unwrap();
    let chain=vec![&wire[1583..2116],&wire[2119..2826],&wire[2829..3621],&wire[3624..4268]];
    let leaf=&wire[932..1570];
    let now=1680004560;
    let raw=document::signature_structure(env.protected,env.payload).unwrap();
    let rp=path::profile(chain[0]).unwrap();let cp=path::profile(chain[1]).unwrap();
    let root_point=&chain[0][rp.point.content+1..rp.point.end];
    let first_tbs=&chain[1][cp.certificate.tbs.start..cp.certificate.tbs.end];

    let mut rows=Vec::new();
    for scenario in 0..3 {
        let mut slots=vec![Slot::empty();if scenario==2 {0}else{2}];
        let mut arena=vec![0;2048];
        let mut monitored=port(None,&mut slots,&mut arena);
        monitored.enrollment_point(root_point);
        if scenario==0 {monitored.signing_point(root_point,first_tbs);}
        monitored.start_client();
        let mut log=Ghost::assume_new();let mut profiles=Ghost::assume_new();
        let key=path::verify_monitored(&NativeVerifier,&root,leaf,&chain,now,&mut log,&mut profiles,&mut monitored).unwrap();
        accept::authenticate_signature_monitored(&NativeVerifier,key.point(),env.protected,env.payload,env.signature,&mut log,&mut monitored).unwrap();
        assert_eq!(monitored.audit_status(),[Some(false),Some(true),None][scenario]);
        assert_eq!(monitored.oracle.completed.len(),5);
        rows.push(monitored.oracle.completed.iter().map(descriptor).collect::<Vec<_>>());
    }
    assert_eq!(rows[0],rows[1]);
    assert_eq!(rows[0],rows[2]);

    let mut fslots=vec![Slot::empty();1];let mut farena=vec![0;100];
    let mut refused=port(Some(0),&mut fslots,&mut farena);
    refused.enrollment_point(root_point);refused.start_client();
    assert!(path::verify_monitored(&NativeVerifier,&root,leaf,&chain,now,
        &mut Ghost::assume_new(),&mut Ghost::assume_new(),&mut refused).is_err());
    assert_eq!(refused.oracle.completed.len(),1);
    assert!(!refused.oracle.completed[0].1);assert_eq!(refused.audit_status(),Some(false));

    let key=path::verify(&NativeVerifier,&root,leaf,&chain,now).unwrap();
    let mut eslots=vec![Slot::empty();2];let mut earena=vec![0;20000];
    let mut split=port(None,&mut eslots,&mut earena);
    let ticket=split.send(key.point(),&raw,env.signature,Ghost::assume_new());
    assert!(split.oracle.pending.is_some() && split.oracle.completed.is_empty());
    split.enrollment_point(key.point());
    assert!(split.receive(ticket));assert_eq!(split.audit_status(),Some(true));
    split.signing_point(key.point(),&raw);
    let same=split.send(key.point(),&raw,env.signature,Ghost::assume_new());
    assert!(split.receive(same));assert_eq!(split.audit_status(),Some(true));
    assert_eq!(split.oracle.completed.len(),2);
    assert_eq!(split.oracle.completed[0],split.oracle.completed[1]);
    assert!(split.oracle.pending.is_none());

    let mut invslots=vec![];let mut invarena=vec![];
    let mut filtered=port(None,&mut invslots,&mut invarena);
    assert!(!p384_signature::dispatch_monitored(&mut filtered,key.point(),&raw,&[0u8;96],Ghost::assume_new()));
    assert!(filtered.oracle.completed.is_empty() && filtered.oracle.pending.is_none());
    assert_eq!(filtered.audit_status(),Some(false));
    assert!(accept::verify_monitored(&NativeVerifier,&root,&wire,now,&mut Ghost::assume_new(),&mut filtered).is_err());
    assert!(filtered.oracle.completed.is_empty());
    println!("{}",json!({"archive_calls":rows[0],"accepted_same_lanes":3,"audit":[false,true,null],
        "returned_false_charges":1,"identical_completed_occurrences":2,"scalar_filter_calls":0,"service_profile_calls":0}));
}
