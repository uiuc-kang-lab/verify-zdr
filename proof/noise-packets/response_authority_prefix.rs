// The checker inserts the original composition::serve body through encode_response.
// The returned length selects exactly the plaintext slice at its next seal call.
use confined_boundary::{Completion, Gate, RequestDisposition, composition::{self, clear, encode_response, Failure, Handler, Transport}, records};
verus! {
fn prepare_service<T: Transport, A: Handler>(gate: &mut Gate, transport: &mut T, handler: &mut A,
    ciphertext: &[u8], request: &mut [u8], response: &mut [u8], encrypted: &mut [u8],
    maximum_request: usize, maximum_response: usize) -> (result: Result<usize,Failure>)
    requires old(gate).valid(), old(handler).ready(),
    ensures final(gate).valid(), final(gate).terminal(), final(handler).ready(),
        final(transport).session()==old(transport).session(), final(transport).endpoint()==old(transport).endpoint(),
        final(transport).transcript()==old(transport).transcript(),
        result.is_ok() ==> final(handler).calls().len()==old(handler).calls().len()+1,
        result.is_err() ==> final(handler).calls() == old(handler).calls(),
        result matches Ok(n) ==> {
            let accepted = final(request)@;
            let record = final(response)@.take(n as int);
            &&& 10 <= n <= final(response)@.len() && n <= maximum_response + 10
            &&& old(transport).incoming(ciphertext@) == Some(accepted)
            &&& records::request_valid(accepted,maximum_request)
            &&& exists|produced:Seq<u8>, c:Completion|
                final(handler).calls() == old(handler).calls().push((accepted.skip(9),produced,c))
                && old(handler).allowed(accepted.skip(9),produced,c)
                && composition::response_for(accepted,produced,c,record,maximum_response)
        },
{
    /* PRODUCTION_SERVE_PREFIX */
    Ok(length)
}
}
