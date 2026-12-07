// Private factoring of the frozen executable approval/handshake/producer checks.
// The replay inserts the entire predecessor body up to its connect call here.
fn prepare<'m,'p,X:Noise,L:Loader,C:client::Primitives,F:FnMut()->bool>(
    pool:&Pool<X>,slot:usize,loaded:&'m Loaded<L>,cache:&'m mut[u32],buffers:text::Buffers<'m>,
    cancelled:F,token:Approved<'p,C>
)->(out:Option<(Model<'m,'p,L,C,F>,usize,usize)>)
    requires pool.valid(),loaded.valid(),token.valid(),
        confined_inference::native_float::native_model(),forall|f:F| f.requires(()),
    ensures out matches Some((model,mr,ms)) ==> {
        let origin=model.origin();
        &&& model.ready() && model.bound() && model.loaded()==*loaded
        &&& origin.policy==token.policy() && origin.encoded==token.offer() && origin.nonce==token.challenge()
        &&& origin.approval==token.approval() && mr==token.request_limit()
        &&& origin.checked_first==token.flight() && origin.request_limit==mr && origin.response_limit==ms
        &&& slot<pool.rows().len()
        &&& pool.rows()[slot as int] matches confined_boundary::source_transport_handoff::pool::Resident::Application(pair)
            && origin.resident==pair.client().session() && origin.transcript==pair.client().transcript()
    },
{
// ORIGINAL_ADMISSION_PREPARATION
    Some((handler,mr as usize,ms as usize))
}
