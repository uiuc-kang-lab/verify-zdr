// Both endpoints call the staged public protocol routes, using ordinary Unix sockets.
fn main() {
    let role=env::args().nth(1).unwrap();
    let mut socket=UnixStream::from(io::stdin().as_fd().try_clone_to_owned().unwrap());
    socket.set_read_timeout(Some(Duration::from_secs(600))).unwrap();
    let mut authority=TestAuthority{checks:0,issued:None};
    let mut expected=policy();
    expected.deployment.model=confined_nitro::config::hex(&env::var("MODEL_SHA256").unwrap()).unwrap();
    expected.deployment.tokenizer=confined_nitro::config::hex(&env::var("TOKENIZER_SHA256").unwrap()).unwrap();
    if role=="server" {
        let weights=fs::read(env::var("ZDR_WEIGHTS").unwrap()).unwrap();
        assert_eq!(&Sha256::digest(&weights)[..],expected.deployment.model);
        assert_eq!(confined_nitro::inference::tokenizer_digest(),expected.deployment.tokenizer);
        let mut workspace=confined_nitro::inference::Workspace::new().unwrap();
        let mut producer=workspace.producer(&weights,||false).unwrap();
        protocol::serve_model(&mut socket,expected.deployment,&mut authority,Box::new(DefaultResolver),&mut producer).unwrap();
        println!("confirmed {}",hex(&authority.issued.unwrap()));
    } else {
        let session=protocol::connect(&mut socket,&expected,&mut authority,Box::new(DefaultResolver)).unwrap();
        assert_eq!(authority.checks,1);
        let body=protocol::encode_request("What is 2 + 2?",8).unwrap();
        let reply=protocol::request(&mut socket,session,&body).unwrap();
        assert_eq!(reply.status(),confined_tee::channel::ResponseStatus::Complete);
        println!("{}",std::str::from_utf8(reply.body()).unwrap());
    }
}
