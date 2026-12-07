"""Reserve public-sized protocol buffers before the cooperative caller's private input grant."""
from pathlib import Path
import sys
from stage_private_ingress import HERE, replace


def stage(root):
    nitro = root/"tee/nitro"
    protocol = nitro/"src/protocol.rs"
    original = protocol.read_text()
    request = original.split("pub fn request(\n",1)[1].split("// Fixed-format body:",1)[0]
    checks, send = request.split("    let (code,n)=effects::request",1)
    checks = checks[checks.index("    let session=session.into_established();"):]
    checks = checks.replace("body.len()", "width").replace("let mut ", "let ")
    # Keep the authenticated effect, exact-size response owner, and all error
    # handling verbatim from the staged protocol. The owner consumes its session.
    reserved = """
pub struct ReservedRequest {
    session: confined_boundary::client::Established<SnowTransport>,
    record: SecretBuffer,
    encrypted: Vec<u8>,
    incoming: Vec<u8>,
    plaintext: SecretBuffer,
}

#[inline(never)]
pub fn reserve_request(session: ClientSession, width: usize) -> io::Result<ReservedRequest> {
""" + checks + """    Ok(ReservedRequest { session, record, encrypted, incoming, plaintext })
}

impl ReservedRequest {
    #[inline(never)]
    pub fn submit(self, stream: &mut (impl Read + Write), body: &[u8]) -> io::Result<Response> {
        let Self {session, mut record, mut encrypted, mut incoming, mut plaintext} = self;
        if body.len().checked_add(9) != Some(record.len()) {
            return Err(effect_failed(effects::Error::Channel(Failure::Length)));
        }
    let (code,n)=effects::request""" + send + "}\n"
    protocol.write_text(replace(original, "// Fixed-format body:", reserved+"\n// Fixed-format body:"))
    main = nitro/"examples/private-ingress-client/main.rs"
    caller = replace(main.read_text(), "    caller_input_ready::confirm()?;",
                     "    let reserved=protocol::reserve_request(session,completion::REQUEST)?;\n"
                     "    caller_input_ready::confirm()?;")
    main.write_text(replace(caller,"protocol::request(&mut stream,session,input.as_ref())?",
                            "reserved.submit(&mut stream,input.as_ref())?"))
    tests = nitro/"tests/private_completion.rs"
    instrumented = replace(tests.read_text(),
        "let result=protocol::request(&mut client,session,&vec![42;width]).unwrap();",
        """let body=vec![42;width];
        allocation_probe::start();
        let reserved=protocol::reserve_request(session,width).unwrap();
        allocation_probe::finish(4);
        let mut observed=allocation_probe::FirstWrite { stream: &mut client, reached: false };
        allocation_probe::start();
        let result=reserved.submit(&mut observed,&body).unwrap();
        assert!(observed.reached);""")
    tests.write_text(instrumented + '\n#[path = "probes/allocation.rs"] mod allocation_probe;\n')
    probes = tests.parent/"probes"
    probes.mkdir(exist_ok=True)
    (probes/"allocation.rs").write_bytes((HERE/"test_reserved_allocations.rs").read_bytes())


if __name__ == "__main__":
    stage(Path(sys.argv[1]))
