//! Caller-side verification. The optional evidence output contains public fields only.
#[allow(dead_code)] mod private_ingress;
#[allow(dead_code)] mod completion;
use confined_nitro::{config::hex,protocol,verify::NitroVerifier};
use confined_tee::channel::ResponseStatus;
use std::{io::{self,Read,Write},net::TcpStream,time::Duration};
use zeroize::Zeroizing;

fn run()->io::Result<()> {
    let args:Vec<_>=std::env::args().skip(1).collect();
    let (args,export)=match args.last().map(String::as_str) {
        Some("--export-public-evidence")=>(&args[..args.len()-1],true),
        _=>(args.as_slice(),false),
    };
    let (args,provided)=match args {
        [base @ .., option, value] if option=="--challenge" =>
            (base,Some(hex::<32>(value).map_err(io::Error::other)?)),
        _=>(args,None),
    };
    let [relay,exe,p0,p1,p2]=args else {return Err(io::Error::other("expected relay, executable, PCR0, PCR1, PCR2"))};
    let err=io::Error::other;
    let policy=completion::policy(hex(exe).map_err(err)?,[hex(p0).map_err(err)?,hex(p1).map_err(err)?,hex(p2).map_err(err)?])?;
    let mut stream=TcpStream::connect(relay)?;
    stream.set_read_timeout(Some(Duration::from_secs(600)))?;
    stream.set_write_timeout(Some(Duration::from_secs(600)))?;
    let session=protocol::connect_nitro(&mut stream,&policy,Box::new(snow::resolvers::DefaultResolver))?;
    let mut input=Zeroizing::new([0u8;completion::REQUEST]);
    std::fs::File::open("/dev/urandom")?.read_exact(&mut input[..64])?;
    if let Some(nonce)=provided { input[..32].copy_from_slice(&nonce); }
    let mut stdin=io::stdin().lock();
    stdin.read_exact(&mut input[64..])?;
    if stdin.read(&mut [0;1])?!=0 {return Err(err("expected exactly 65 input bytes"));}
    let response=protocol::request(&mut stream,session,input.as_ref())?;
    if response.status()!=ResponseStatus::Complete {return Err(err("delivery failed"));}
    let (service,doc)=completion::verify(response.body(),input[..32].try_into().unwrap(),
        input[32..64].try_into().unwrap(),&policy,&mut NitroVerifier)?;
    if export {
        let mut out=io::stdout().lock();
        out.write_all(&input[..64])?;
        out.write_all(service)?;
        out.write_all(doc)?;
    }
    Ok(())
}
fn main()->io::Result<()> {run()}
