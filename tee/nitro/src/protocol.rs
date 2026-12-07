//! One stream, one attested session, one request. No plaintext transport fallback.
use crate::config::{CHANNEL, MAX_INPUT, MAX_NEW_TOKENS};
use confined_boundary::{effects, stream::{Checked, Raw, Step}, composition::{Handler, Failure}, Completion};
use confined_tee::{
    channel::*, memory::SecretBuffer,
    policy::{DeploymentIdentity, Policy},
};
use sha2::{Digest, Sha256};
use snow::resolvers::BoxedCryptoResolver;
use std::io::{self, Read, Write};
use zeroize::Zeroizing;
fn failed(_: Error) -> io::Error {
    io::Error::other("confidential session failed")
}
fn effect_failed(_: effects::Error) -> io::Error {
    io::Error::other("confidential session failed")
}

// Narrow audited primitive boundary: one native Read/Write call. Retry,
// short-transfer, and zero-progress handling are checked in boundary::stream.
// For the deployed TCP/VSOCK streams a successful call transfers exactly the
// returned prefix and an error transfers nothing. Arbitrary Read/Write impls
// must satisfy the same premise; Rust's trait bound alone does not prove it.
struct StreamIo<'a,S>(&'a mut S);
impl<S:Read+Write> Raw for StreamIo<'_,S> {
    fn read_once(&mut self,bytes:&mut[u8])->Step { io_step(self.0.read(bytes)) }
    fn write_once(&mut self,bytes:&[u8])->Step { io_step(self.0.write(bytes)) }
    fn flush_once(&mut self)->bool { self.0.flush().is_ok() }
}
fn io_step(result:io::Result<usize>)->Step {
    match result {
        Ok(n)=>Step::Progress(n),
        Err(e) if e.kind()==io::ErrorKind::Interrupted=>Step::Interrupted,
        Err(_)=>Step::Failed,
    }
}
struct ReceiptHash;
impl effects::Hash for ReceiptHash {
    fn sha256(bytes:&[u8])->[u8;32] { Sha256::digest(bytes).into() }
}

// Compatibility adapter only: arbitrary closures have no verified inference
// semantics or effect-frame guarantee. The production service uses its checked
// producer through serve_model below.
struct Callback<F>(Option<F>);
impl<F:FnOnce(&[u8],&mut[u8])->Result<usize,ServiceError>> Handler for Callback<F> {
    fn invoke(&mut self,request:&[u8],output:&mut[u8])->Completion {
        match self.0.take().map(|handler|handler(request,output)) {
            Some(Ok(n))=>Completion::Complete(n),
            Some(Err(ServiceError::Rejected))=>Completion::Rejected,
            Some(Err(ServiceError::Cancelled))=>Completion::Cancelled,
            Some(Err(ServiceError::Failed))|None=>Completion::Failed,
        }
    }
}

pub fn serve(
    stream: &mut (impl Read + Write),
    identity: DeploymentIdentity,
    provider: &mut impl EvidenceProvider,
    resolver: BoxedCryptoResolver,
    handler: impl FnOnce(&[u8], &mut [u8]) -> Result<usize, ServiceError>,
) -> io::Result<()> {
    serve_producer(stream,identity,provider,resolver,&mut Callback(Some(handler)))
}

/// Generic Handler route: attestation, handshake, decrypt/handler/encrypt and
/// network writes use the checked orchestrator. Concrete Handler semantics
/// require a separate proof; the measured service uses serve_model below.
pub fn serve_producer(
    stream:&mut(impl Read+Write),identity:DeploymentIdentity,provider:&mut impl EvidenceProvider,
    resolver:BoxedCryptoResolver,producer:&mut impl Handler,
)->io::Result<()> {
    let deployment=[identity.executable,identity.model,identity.tokenizer,identity.configuration];
    let mut primitives=server_primitives(provider,resolver).map_err(failed)?;
    let mut offer=vec![0;MAX_OFFER_BYTES];
    let mut incoming=vec![0;MAX_RECORD_BYTES];
    let mut request=SecretBuffer::new(CHANNEL.max_request_bytes as usize+9);
    let mut response=SecretBuffer::new(CHANNEL.max_response_bytes as usize+10);
    let mut encrypted=vec![0;CHANNEL.max_response_bytes as usize+26];
    effects::serve(&mut Checked::new(StreamIo(stream)),&mut primitives,producer,&deployment,
        CHANNEL.max_request_bytes,CHANNEL.max_response_bytes,&mut offer,&mut incoming,
        request.as_mut_slice(),response.as_mut_slice(),&mut encrypted).result.map_err(effect_failed)
}

/// Measured service route: instantiate the checked effect theorem with the
/// concrete tokenizer/model producer, including the authenticated-input link.
#[cfg(feature="service")]
pub fn serve_model<F:FnMut()->bool>(
    stream:&mut(impl Read+Write),identity:DeploymentIdentity,provider:&mut impl EvidenceProvider,
    resolver:BoxedCryptoResolver,producer:&mut confined_producer::Producer<'_,F>,
)->io::Result<()> {
    let deployment=[identity.executable,identity.model,identity.tokenizer,identity.configuration];
    let mut primitives=server_primitives(provider,resolver).map_err(failed)?;
    let mut offer=vec![0;MAX_OFFER_BYTES];
    let mut incoming=vec![0;MAX_RECORD_BYTES];
    let mut request=SecretBuffer::new(CHANNEL.max_request_bytes as usize+9);
    let mut response=SecretBuffer::new(CHANNEL.max_response_bytes as usize+10);
    let mut encrypted=vec![0;CHANNEL.max_response_bytes as usize+26];
    confined_producer::service::serve(&mut Checked::new(StreamIo(stream)),&mut primitives,producer,&deployment,
        CHANNEL.max_request_bytes,CHANNEL.max_response_bytes,&mut offer,&mut incoming,
        request.as_mut_slice(),response.as_mut_slice(),&mut encrypted).result.map_err(effect_failed)
}

pub fn connect(
    stream: &mut (impl Read + Write),
    policy: &Policy,
    verifier: &mut impl EvidenceVerifier,
    resolver: BoxedCryptoResolver,
) -> io::Result<ClientSession> {
    let (nonce,resolver)=ClientStart::new(resolver).map_err(failed)?.into_effect_parts();
    connect_with(stream, policy, nonce, client_primitives(verifier,resolver))
}

/// Production Nitro verification feeds the checked claims directly into the
/// policy and handshake state, with the compiled AWS root and current clock.
#[cfg(feature="client")]
pub fn connect_nitro(stream:&mut(impl Read+Write),policy:&Policy,resolver:BoxedCryptoResolver)
    ->io::Result<ClientSession>
{
    let (nonce,resolver)=ClientStart::new(resolver).map_err(failed)?.into_effect_parts();
    let primitives=confined_boundary::nitro_client::Attested {
        authority:crate::verify::NativeVerifier,noise:confined_tee::channel::noise_initiator(resolver),
    };
    connect_with(stream,policy,nonce,primitives)
}

fn connect_with<P:confined_boundary::client::Primitives<Handshake=confined_tee::channel::NoiseHandshake>>(
    stream:&mut(impl Read+Write),policy:&Policy,nonce:[u8;32],mut primitives:P,
)->io::Result<ClientSession> {
    let deployment=[policy.deployment.executable,policy.deployment.model,
        policy.deployment.tokenizer,policy.deployment.configuration];
    let expected=confined_boundary::policy::Policy {
        platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&deployment,
    };
    let mut offer=vec![0;MAX_OFFER_BYTES];
    effects::connect(&mut Checked::new(StreamIo(stream)),&mut primitives,expected,&nonce,&mut offer)
        .result.map(ClientSession::from_established).map_err(effect_failed)
}
pub fn request(
    stream: &mut (impl Read + Write),
    session: ClientSession,
    body: &[u8],
) -> io::Result<Response> {
    let session=session.into_established();
    let (maximum_request,maximum_response)=session.limits();
    if body.len()>maximum_request as usize { return Err(effect_failed(effects::Error::Channel(Failure::Length))); }
    let mut record=SecretBuffer::new(body.len()+9);
    let mut encrypted=vec![0;body.len()+25];
    let mut incoming=vec![0;MAX_RECORD_BYTES];
    let mut plaintext=SecretBuffer::new(maximum_response as usize+10);
    let (code,n)=effects::request::<_,_,ReceiptHash>(&mut Checked::new(StreamIo(stream)),session,&[0;8],body,
        record.as_mut_slice(),&mut encrypted,&mut incoming,plaintext.as_mut_slice())
        .result.map_err(effect_failed)?;
    // The authenticated prefix is copied into an exactly sized wiping owner;
    // both allocations erase on drop. Only the client receives this plaintext.
    let mut exact=SecretBuffer::new(n);
    exact.as_mut_slice().copy_from_slice(&plaintext.as_slice()[..n]);
    Response::from_adapter_parts(exact,code).map_err(failed)
}

// Fixed-format body: ZNR1 | max_new_tokens u32 BE | UTF8 user text.
// No client-selected system prompt, allocation size, file path, or runtime option.
pub fn encode_request(text: &str, tokens: usize) -> Result<Zeroizing<Vec<u8>>, ServiceError> {
    if text.len() > MAX_INPUT || tokens == 0 || tokens > MAX_NEW_TOKENS {
        return Err(ServiceError::Rejected);
    }
    let mut body = Zeroizing::new(Vec::with_capacity(8 + text.len()));
    body.extend_from_slice(b"ZNR1");
    body.extend_from_slice(&(tokens as u32).to_be_bytes());
    body.extend_from_slice(text.as_bytes());
    Ok(body)
}
pub fn decode_request(body: &[u8]) -> Result<(&str, usize), ServiceError> {
    let tokens =
        confined_boundary::records::inference_tokens(body, MAX_INPUT, MAX_NEW_TOKENS as u32)
            .ok_or(ServiceError::Rejected)? as usize;
    let text = std::str::from_utf8(&body[8..]).map_err(|_| ServiceError::Rejected)?;
    Ok((text, tokens))
}
#[cfg(test)]
mod tests {
    use super::*;
    use confined_boundary::effects::Io;
    use std::collections::VecDeque;

    #[test]
    fn native_stream_adapter_retries_interrupted_and_partial_calls() {
        struct Script { input: VecDeque<u8>, output: Vec<u8>, read_interrupted: bool, write_interrupted: bool }
        impl Read for Script {
            fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
                self.read_interrupted = !self.read_interrupted;
                if self.read_interrupted { return Err(io::ErrorKind::Interrupted.into()); }
                if bytes.is_empty() || self.input.is_empty() { return Ok(0); }
                bytes[0] = self.input.pop_front().unwrap();
                Ok(1)
            }
        }
        impl Write for Script {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.write_interrupted = !self.write_interrupted;
                if self.write_interrupted { return Err(io::ErrorKind::Interrupted.into()); }
                if bytes.is_empty() { return Ok(0); }
                self.output.push(bytes[0]);
                Ok(1)
            }
            fn flush(&mut self) -> io::Result<()> { Ok(()) }
        }
        let mut native = Script { input: b"input".iter().copied().collect(), output: Vec::new(),
            read_interrupted: false, write_interrupted: false };
        let mut bytes = [0; 5];
        {
            let mut checked = Checked::new(StreamIo(&mut native));
            assert!(checked.read_exact(&mut bytes));
            assert!(checked.write_all(b"output"));
            assert!(checked.flush());
        }
        assert_eq!(&bytes, b"input");
        assert_eq!(native.output, b"output");
        assert!(matches!(io_step(Err(io::ErrorKind::BrokenPipe.into())), Step::Failed));
        assert!(matches!(io_step(Ok(0)), Step::Progress(0)));
    }

    #[test]
    fn request_bounds_and_encoding() {
        let b = encode_request("hello", 32).unwrap();
        assert_eq!(decode_request(&b), Ok(("hello", 32)));
        for bad in [
            &b[..7],
            b"ZNR1\0\0\0\0",
            b"ZNR1\0\0\0\x01\xff",
            b"ZNR2\0\0\0\x01",
        ] {
            assert!(decode_request(bad).is_err());
        }
        assert!(encode_request("x", 257).is_err());
        assert!(encode_request(&"x".repeat(MAX_INPUT + 1), 1).is_err());
    }
}
