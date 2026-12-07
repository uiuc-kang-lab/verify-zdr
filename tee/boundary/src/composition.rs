//! Executable protocol composition, parameterized only by cryptographic
//! primitives and the application producer. Implementations of these contracts
//! must be verified or separately listed as trusted. The orchestrator itself
//! is compiled from this verified source; no reported admission flag is used.
use vstd::prelude::*;
use crate::{Completion, Gate, RequestDisposition, records};

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum Failure { Length, Crypto, Protocol }

/// Byte-precise Noise adapter obligations. `incoming` is the plaintext accepted
/// by this receiving key/counter state, not a caller-supplied authentication bit.
/// `outgoing` describes the ciphertext produced under this sending state.
pub trait Transport {
    spec fn session(&self) -> crate::handshake::Session;
    spec fn endpoint(&self) -> crate::handshake::Endpoint;
    spec fn transcript(&self) -> Seq<Seq<u8>>;
    spec fn incoming(&self, ciphertext: Seq<u8>) -> Option<Seq<u8>>;
    spec fn outgoing(&self, ciphertext: Seq<u8>, plaintext: Seq<u8>) -> bool;
    spec fn received(&self) -> Seq<Seq<u8>>;
    spec fn sent(&self) -> Seq<Seq<u8>>;

    fn open(&mut self, ciphertext: &[u8], plaintext: &mut [u8]) -> (result: Result<usize, Failure>)
        ensures final(self).session() == old(self).session(), final(self).endpoint() == old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),
            final(plaintext)@.len() == old(plaintext)@.len(),
            final(self).sent() == old(self).sent(),
            forall|c: Seq<u8>, p: Seq<u8>| final(self).outgoing(c, p) == old(self).outgoing(c, p),
            match result {
                Ok(n) => n <= final(plaintext)@.len()
                    && old(self).incoming(ciphertext@) == Some(final(plaintext)@.subrange(0, n as int))
                    && final(self).received() == old(self).received().push(final(plaintext)@.subrange(0, n as int)),
                Err(_) => final(self).received() == old(self).received(),
            },
    ;

    fn seal(&mut self, plaintext: &[u8], ciphertext: &mut [u8]) -> (result: Result<usize, Failure>)
        ensures final(self).session() == old(self).session(), final(self).endpoint() == old(self).endpoint(),
            final(self).transcript()==old(self).transcript(),
            final(ciphertext)@.len() == old(ciphertext)@.len(),
            final(self).received() == old(self).received(),
            match result {
                Ok(n) => n <= final(ciphertext)@.len()
                    && old(self).outgoing(final(ciphertext)@.subrange(0, n as int), plaintext@)
                    && final(self).sent() == old(self).sent().push(plaintext@),
                Err(_) => final(self).sent() == old(self).sent(),
            },
    ;
}

/// Producer proof obligation: each invocation consumes this exact request body
/// and establishes its concrete allowed-output relation. No generic relation is
/// asserted true here. A plain Rust callback adapter remains unverified until a
/// concrete implementation of these contracts has been checked by Verus.
pub trait Handler {
    spec fn ready(&self) -> bool;
    spec fn calls(&self) -> Seq<(Seq<u8>, Seq<u8>, Completion)>;
    spec fn allowed(&self, request: Seq<u8>, output: Seq<u8>, completion: Completion) -> bool;

    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> (completion: Completion)
        requires old(self).ready(),
        ensures final(self).ready(), final(output)@.len() == old(output)@.len(),
            final(self).calls() == old(self).calls().push((request@, final(output)@, completion)),
            old(self).allowed(request@, final(output)@, completion),
    ;
}

pub open spec fn selected(completion: Completion, output: Seq<u8>, code: u8, body: Seq<u8>) -> bool {
    match completion {
        Completion::Complete(n) => if n <= output.len() {
            code == 0 && body == output.subrange(0, n as int)
        } else { code == 3 && body == Seq::<u8>::empty() },
        Completion::Rejected => code == 1 && body == Seq::<u8>::empty(),
        Completion::Cancelled => code == 2 && body == Seq::<u8>::empty(),
        Completion::Failed => code == 3 && body == Seq::<u8>::empty(),
    }
}

/// Exact relation between accepted request, the producer's completed buffer,
/// and the only response plaintext that may be passed to authenticated encryption.
pub open spec fn response_for(request: Seq<u8>, produced: Seq<u8>, completion: Completion,
    response: Seq<u8>, maximum: usize) -> bool {
    &&& records::response_valid(response, request.subrange(1, 9), maximum)
    &&& selected(completion, produced, response[9], response.subrange(10, response.len() as int))
}

pub fn clear(bytes: &mut [u8])
    ensures final(bytes)@.len() == old(bytes)@.len(),
        forall|i: int| 0 <= i < final(bytes)@.len() ==> #[trigger] final(bytes)@[i] == 0,
{
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes@.len(), bytes@.len() == old(bytes)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] == 0,
        decreases bytes.len() - i,
    { bytes[i] = 0; i += 1; }
}

pub fn encode_response(gate: &mut Gate, response: &mut [u8], request: &[u8], completion: Completion)
    -> (length: usize)
    requires old(gate).valid(), old(gate).running(),
        request@.len() >= 9, old(response)@.len() >= 10,
    ensures 10 <= length <= final(response)@.len(),
        final(gate).valid(), final(gate).terminal(),
        final(response)@.len() == old(response)@.len(),
        response_for(request@, old(response)@.subrange(10, old(response)@.len() as int),
            completion, final(response)@.subrange(0, length as int), (old(response)@.len() - 10) as usize),
{
    let capacity = response.len() - 10;
    let release = gate.finish(completion, capacity, capacity);
    let release = match release { Some(r) => r, None => { assert(false); return 10; } };
    let (code, length) = release.into_parts();
    if code != 0 { clear(response); }
    let ghost selected_body = response@.subrange(10, 10 + length);
    proof {
        if code == 0 {
            assert(selected_body =~= old(response)@.subrange(10, old(response)@.len() as int).subrange(0, length as int));
        } else { assert(selected_body =~= Seq::<u8>::empty()); }
        assert(selected(completion, old(response)@.subrange(10, old(response)@.len() as int), code, selected_body));
    }
    response[0] = 2;
    response[9] = code;
    proof { assert(response@.subrange(10, 10 + length) =~= selected_body); }
    let mut i = 0usize;
    while i < 8
        invariant i <= 8, response@.len() == old(response)@.len(), response@.len() >= 10,
            request@.len() >= 9,
            response@[0] == 2, response@[9] == code,
            code <= 3, length <= capacity, capacity == response@.len() - 10,
            code != 0 ==> length == 0,
            selected(completion, old(response)@.subrange(10, old(response)@.len() as int),
                code, selected_body),
            response@.subrange(10, 10 + length) == selected_body,
            forall|j: int| 0 <= j < i ==> #[trigger] response@[1 + j] == request@[1 + j],
        decreases 8 - i,
    {
        response[1 + i] = request[1 + i];
        proof { assert(response@.subrange(10, 10 + length) =~= selected_body); }
        i += 1;
    }
    proof {
        assert(request@.subrange(1, 9).len() == 8);
        assert forall|j: int| 0 <= j < 8 implies response@.subrange(0, 10 + length)[j + 1] == request@.subrange(1, 9)[j] by {
            assert(response@[1 + j] == request@[1 + j]);
        }
        assert(response@.subrange(0, 10 + length).subrange(10, 10 + length) =~= selected_body);
    }
    10 + length
}

/// The actual one-request server control flow. No handler call is reachable
/// before successful `open` and validation of those exact plaintext bytes.
/// The only argument to `seal` is the selected response for that invocation.
pub fn serve<T: Transport, H: Handler>(gate: &mut Gate, transport: &mut T, handler: &mut H,
    ciphertext: &[u8], request: &mut [u8], response: &mut [u8], encrypted: &mut [u8],
    maximum_request: usize, maximum_response: usize) -> (result: Result<usize, Failure>)
    requires old(gate).valid(), old(handler).ready(),
    ensures final(gate).valid(), final(gate).terminal(), final(handler).ready(),
        final(transport).session() == old(transport).session(), final(transport).endpoint() == old(transport).endpoint(),
        final(transport).transcript()==old(transport).transcript(),
        old(gate).terminal() ==> final(handler).calls() == old(handler).calls()
            && final(transport).sent() == old(transport).sent(),
        final(request)@.len() == old(request)@.len(),
        final(response)@.len() == old(response)@.len(),
        final(encrypted)@.len() == old(encrypted)@.len(),
        old(handler).calls().len() <= final(handler).calls().len() <= old(handler).calls().len() + 1,
        final(handler).calls().len() > old(handler).calls().len() ==>
            exists|accepted: Seq<u8>, produced: Seq<u8>, completion: Completion|
                old(transport).incoming(ciphertext@) == Some(accepted)
                && records::request_valid(accepted, maximum_request)
                && final(handler).calls() == old(handler).calls().push((accepted.subrange(9, accepted.len() as int), produced, completion))
                && old(handler).allowed(accepted.subrange(9, accepted.len() as int), produced, completion),
        match result {
            Ok(n) => 26 <= n <= final(encrypted)@.len() && n as int - 16 <= final(response)@.len()
                && old(transport).outgoing(final(encrypted)@.subrange(0, n as int), final(response)@.subrange(0, n as int - 16))
                && exists|accepted: Seq<u8>, produced: Seq<u8>, completion: Completion|
                    old(transport).incoming(ciphertext@) == Some(accepted)
                    && records::request_valid(accepted, maximum_request)
                    && final(handler).calls() == old(handler).calls().push((accepted.subrange(9, accepted.len() as int), produced, completion))
                    && old(handler).allowed(accepted.subrange(9, accepted.len() as int), produced, completion)
                    && final(transport).sent() == old(transport).sent().push(final(response)@.subrange(0, n as int - 16))
                    && response_for(accepted, produced, completion, final(response)@.subrange(0, n as int - 16), maximum_response),
            Err(_) => true,
        },
{
    if !gate.is_fresh() { gate.fail(); return Err(Failure::Protocol); }
    if maximum_request > 61440 || maximum_response > 61440
        || ciphertext.len() < 25 || ciphertext.len() > maximum_request + 25
        || request.len() != ciphertext.len() - 16
        || response.len() != maximum_response + 10
        || encrypted.len() != maximum_response + 26 { gate.fail(); return Err(Failure::Length); }
    let n = match transport.open(ciphertext, request) {
        Ok(n) => n, Err(e) => { gate.fail(); return Err(e); }
    };
    if n != request.len() || !records::validate_request(request, maximum_request) {
        gate.fail(); return Err(Failure::Protocol);
    }
    let ghost accepted = request@;
    proof { assert(request@.subrange(0, n as int) =~= request@); }
    let _admitted = gate.admit(RequestDisposition::DecryptedAndWellFormed);
    let _entered = gate.enter_handler();
    assert(_admitted && _entered);
    clear(response);
    let completion = handler.invoke(&request[9..], &mut response[10..]);
    let ghost produced = response@.subrange(10, response@.len() as int);
    let length = encode_response(gate, response, request, completion);
    let n = match transport.seal(&response[..length], encrypted) { Ok(n) => n, Err(e) => return Err(e) };
    if n != length + 16 { return Err(Failure::Protocol); }
    Ok(n)
}

/// Construct and encrypt the exact authorized client request, including its ID.
pub fn send_request<T: Transport>(transport: &mut T, id: &[u8;8], body: &[u8],
    record: &mut [u8], ciphertext: &mut [u8], maximum: usize) -> (result: Result<usize, Failure>)
    ensures final(transport).session() == old(transport).session(), final(transport).endpoint() == old(transport).endpoint(),
        final(transport).transcript()==old(transport).transcript(),
        final(transport).received()==old(transport).received(),
        final(record)@.len() == old(record)@.len(),
        final(ciphertext)@.len() == old(ciphertext)@.len(),
        match result {
            Ok(n) => n == 25 + body@.len() && n <= final(ciphertext)@.len()
                && records::request_valid(final(record)@, maximum)
                && final(record)@.subrange(1,9) == id@
                && final(record)@.subrange(9,final(record)@.len() as int) == body@
                && old(transport).outgoing(final(ciphertext)@.subrange(0,n as int),final(record)@)
                && final(transport).sent() == old(transport).sent().push(final(record)@),
            Err(_) => true,
        },
{
    if maximum > 61440 || body.len() > maximum
        || record.len() != body.len() + 9 || ciphertext.len() != body.len() + 25 {
        return Err(Failure::Length);
    }
    record[0] = 1;
    crate::preimage::copy_at(record, 1, id);
    crate::preimage::copy_at(record, 9, body);
    let n = match transport.seal(record, ciphertext) { Ok(n) => n, Err(e) => return Err(e) };
    if n != record.len() + 16 { return Err(Failure::Protocol); }
    Ok(n)
}

/// No client plaintext is returned until both cryptographic authentication and
/// exact expected-ID/status/length validation have succeeded.
pub fn receive_response<T: Transport>(transport: &mut T, ciphertext: &[u8], id: &[u8;8],
    plaintext: &mut [u8], maximum: usize) -> (result: Result<u8, Failure>)
    ensures final(transport).session() == old(transport).session(), final(transport).endpoint() == old(transport).endpoint(),
        final(transport).transcript()==old(transport).transcript(),
        final(plaintext)@.len() == old(plaintext)@.len(),
        match result {
            Ok(code) => old(transport).incoming(ciphertext@) == Some(final(plaintext)@)
                && records::response_valid(final(plaintext)@, id@, maximum)
                && code == final(plaintext)@[9]
                && (code != 0 ==> final(plaintext)@.len() == 10),
            Err(_) => true,
        },
{
    if maximum > 61440 || ciphertext.len() < 26 || ciphertext.len() > maximum + 26
        || plaintext.len() != ciphertext.len() - 16 { return Err(Failure::Length); }
    let n = match transport.open(ciphertext, plaintext) { Ok(n) => n, Err(e) => return Err(e) };
    if n != plaintext.len() { return Err(Failure::Protocol); }
    proof { assert(plaintext@.subrange(0,n as int) =~= plaintext@); }
    match records::validate_response(plaintext, id, maximum) {
        Some(code) => Ok(code), None => Err(Failure::Protocol),
    }
}
}
