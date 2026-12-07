
// Appended only to the test fixture in the private Cargo workspace.
mod native_probe {
    use super::*;
    use std::{
        collections::BTreeSet,
        io::{self, Read, Write},
        net::{TcpListener, TcpStream},
        path::Path,
        process::{Child, Command, Stdio},
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };

    const PROMPT: &[u8] = b"public reference input\n";

    struct Guest(Child);
    impl Drop for Guest {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    fn now() -> u64 {
        SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()
    }

    fn accept(listener: &TcpListener, guest: &mut Guest) -> TcpStream {
        listener.set_nonblocking(true).unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            match listener.accept() {
                Ok((socket, _)) => {
                    socket.set_nonblocking(false).unwrap();
                    socket.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
                    socket.set_write_timeout(Some(Duration::from_secs(20))).unwrap();
                    return socket;
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    assert!(guest.0.try_wait().unwrap().is_none(), "client exited before connecting");
                    assert!(Instant::now() < deadline, "client did not connect");
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(e) => panic!("listener: {e}"),
            }
        }
    }

    fn run_case(fixture: &mut Fixture, profiles: &Value, name: &str, other: &str,
                cpu: &str, out: &Path) -> [u8; 32] {
        let profile = &profiles[name];
        let current = policy(profile);
        let raw_policy = packaged(&current);
        fixture.policy = serde_json::to_value(&current).unwrap();
        let path = out.join(format!("{name}-{cpu}.policy"));
        fs::write(&path, &raw_policy).unwrap();
        let trace = out.join(format!("{name}-{cpu}.trace"));
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let (mut reader, mut writer) = io::pipe().unwrap();
        writer.write_all(PROMPT).unwrap();
        drop(writer);
        let mut guest = Guest(Command::new(env::var_os("ZDR_NATIVE_QEMU").unwrap())
            .env_clear().args(["-cpu", cpu, "-one-insn-per-tb", "-d", "exec,nochain",
                               "-dfilter", "0x389894+0xec,0x384ee8+4", "-D"])
            .arg(trace).arg(env::var_os("ZDR_NATIVE_CLIENT").unwrap()).arg(path)
            .arg(listener.local_addr().unwrap().to_string()).arg("8")
            .stdin(reader.try_clone().unwrap()).stdout(Stdio::piped()).stderr(Stdio::piped())
            .spawn().unwrap());
        let mut socket = accept(&listener, &mut guest);
        let mut header = [0; 4];
        socket.read_exact(&mut header).unwrap();
        assert_eq!(u32::from_be_bytes(header), 32);
        let mut challenge = [0; 32];
        socket.read_exact(&mut challenge).unwrap();
        let responder: [u8; 32] = PKey::generate_x25519().unwrap().raw_public_key().unwrap().try_into().unwrap();
        let issued_at = now();
        let raw = fixture.signed_offer_for(issued_at, challenge, responder);
        socket.write_all(&(raw.len() as u32).to_be_bytes()).unwrap();
        socket.write_all(&raw).unwrap();
        let mut next = [0; 1];
        assert_eq!(socket.read(&mut next).unwrap(), 0);
        let ended_at = now();
        assert!(ended_at >= issued_at && ended_at - issued_at <= 30);
        assert_eq!(guest.0.wait().unwrap().code(), Some(1));
        let mut stdout = Vec::new();
        guest.0.stdout.take().unwrap().read_to_end(&mut stdout).unwrap();
        assert!(stdout.is_empty());
        let mut stderr = Vec::new();
        guest.0.stderr.take().unwrap().read_to_end(&mut stderr).unwrap();
        assert_eq!(stderr, b"nitro-client: request failed\n");
        let mut retained = Vec::new();
        reader.read_to_end(&mut retained).unwrap();
        assert_eq!(retained, PROMPT);

        let decoded = offer::decode(&raw).unwrap();
        let envelope = attestation_parser::decode(decoded.evidence).unwrap();
        let document = attestation_document::parse(envelope.payload).unwrap();
        assert_eq!(document.cabundle.as_slice(), &[fixture.root.as_slice()]);
        let expected = current.policy().unwrap();
        for time in issued_at..=ended_at {
            let local = fixture.authority(time);
            let signed = attestation_acceptance::verify(&local, local.root(), decoded.evidence, time).unwrap();
            assert_eq!(signed.evidence().measurement, expected.measurement);
            assert_eq!(*signed.evidence().binding, document.report_data);
            let accepted = approval::verify(&raw_policy, challenge, local, &raw).unwrap();
            assert_eq!(accepted.challenge, approval::hex(&challenge));
            assert_eq!(accepted.responder_key, approval::hex(&responder));
            assert_eq!(accepted.offer_sha256, approval::hex(&Sha256::digest(&raw)));
            let aws = AtTime::new(time);
            assert!(matches!(attestation_acceptance::verify(&aws, aws.root(), decoded.evidence, time),
                Err(attestation_acceptance::Rejection::Path(attestation_path::Rejection::Root))));
            assert!(approval::verify(&raw_policy, challenge, aws, &raw).is_err());
        }
        let mut wrong = challenge;
        wrong[0] ^= 1;
        let valid = || fixture.authority(issued_at);
        assert!(approval::verify(&raw_policy, wrong, valid(), &raw).is_err());
        assert!(approval::verify(&packaged(&policy(&profiles[other])), challenge, valid(), &raw).is_err());
        let mut damaged = raw.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(approval::verify(&raw_policy, challenge, valid(), &damaged).is_err());
        let facts = json!({
            "challenge": approval::hex(&challenge), "offer": approval::hex(&raw),
            "issued_at": issued_at, "socket_eof_at": ended_at, "fixture_root_bytes": fixture.root.len(),
            "report_data": approval::hex(&document.report_data), "measurement": approval::hex(&expected.measurement),
            "pcrs": document.pcrs.map(|p| approval::hex(&p)),
        });
        fs::write(out.join(format!("{name}-{cpu}.json")), serde_json::to_vec(&facts).unwrap()).unwrap();
        challenge
    }

    #[test]
    fn stock_client_root_decision() {
        let report: Value = serde_json::from_slice(&fs::read(env::var_os("ZDR_NATIVE_PROFILES").unwrap()).unwrap()).unwrap();
        let profiles = &report.get("qualification").unwrap_or(&report)["profiles"];
        let out = PathBuf::from(env::var_os("ZDR_NATIVE_OUTPUT").unwrap());
        let mut fixture = Fixture::new();
        let mut observed = BTreeSet::new();
        for (name, other) in [("original", "framed"), ("framed", "original")] {
            for cpu in ["cortex-a53", "max"] {
                assert!(observed.insert(run_case(&mut fixture, profiles, name, other, cpu, &out)));
            }
        }
    }
}
