// Staged next to the exact production ReceiptHash. Callers can supply public
// wire I/O and the trusted approval provider. The resulting one-use handle has
// no extractor and its exchange method accepts only the authorized length.
use confined_boundary::{
    client, effects::dummy_client, noise_nk, policy::Policy,
};
use confined_tee::noise::Primitives as SnowPrimitives;

pub struct ClientWire(dummy_client::Ready<SnowPrimitives>);

impl ClientWire {
    pub fn start<I, P>(
        io: &mut I, primitives: &mut P, policy: Policy<'_>, challenge: &[u8; 32],
    ) -> Result<Self, effects::Error>
    where
        I: effects::Io,
        P: client::Primitives<Handshake = noise_nk::Handshake<SnowPrimitives>>,
    {
        dummy_client::start(io, primitives, policy, challenge).result.map(Self)
    }

    pub fn exchange(self, io: &mut impl effects::Io, authorized_length: usize)
        -> Result<(), effects::Error>
    {
        dummy_client::exchange::<_, SnowPrimitives, ReceiptHash>(self.0, io, authorized_length)
    }
}
