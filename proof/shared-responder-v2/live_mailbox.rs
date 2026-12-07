//! Private functional adapter for the staged issuer and both real V2 callbacks.
use super::source_join::{Host, Split};
use super::*;
use confined_boundary::effects::Io;
use issued_inputs::{Cursor, Fields, Submission};
use issued_outputs::{issuer_mailbox::Mail, Issued, Packet, Reply, Setup};
use query_driver::{Address, Input};
use std::{cell::RefCell, collections::BTreeMap, rc::Rc};

type Link<'run, S, K, F> = Rc<RefCell<Mail<'run, S, K, F>>>;
pub struct Port<'run, S: measured_server::Primitives, K: nk::Primitives, F: Handler, L> {
    link: Link<'run, S, K, F>,
    keys: BTreeMap<usize, [u8; 32]>,
    release: L,
}
fn frame(bytes: &[u8]) -> Vec<u8> {
    [(bytes.len() as u32).to_be_bytes().as_slice(), bytes].concat()
}
impl<
        'run,
        S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
        K: nk::Primitives,
        F: Handler,
        L: Split,
    > RawPort for Port<'run, S, K, F, L>
{
    fn exchange(&mut self, raw: &Submission<'_>) -> Option<Reply> {
        match (raw.port, raw.address, raw.fields) {
            (Input::Start, Address::Root, Fields::Unit) => Some(Reply::Start(
                Setup {
                    hash_key: vec![],
                    profile: vec![],
                    anchor: vec![],
                },
                Cursor::Genesis,
            )),
            (Input::Context, _, _) => {
                let (ctx, challenge, body) = self.link.borrow_mut().context(raw)?;
                let next = Cursor::NextResponder(ctx as u128 + 1);
                let Some(wire) = body else {
                    return Some(Reply::Context(next, Issued::Refused));
                };
                let key = confined_boundary::offer::decode(&wire)?.key;
                assert!(self.keys.insert(ctx, key).is_none());
                Some(Reply::Context(
                    next,
                    Issued::Ready(frame(&challenge), frame(&wire)),
                ))
            }
            (Input::ResponderFlight, _, _) => {
                let (ctx, first, second) = self.link.borrow_mut().peer(raw)?;
                let key = self.keys.remove(&ctx)?;
                let status = self.release.external(ctx, &key, &first, &second);
                Some(Reply::Second(
                    Packet {
                        point: second[..32].try_into().unwrap(),
                        tag: second[32..].to_vec(),
                        frame: frame(&second),
                    },
                    status,
                ))
            }
            _ => None,
        }
    }
}
enum Row<'run, S: measured_server::Primitives, K: nk::Primitives, F: Handler> {
    Closed,
    Offered(
        usize,
        ReservedSource<'run>,
        owned::SourceOffered<'run, S, F>,
    ),
    Prepared(
        usize,
        ReservedSource<'run>,
        owned::SourceSecond<'run, S, K, F>,
    ),
    Bound(usize, bool, BoundSource<'run, S, K, F>),
}
pub struct Live<'run, 'held, A, S: measured_server::Primitives, K: nk::Primitives, F: Handler> {
    parts: IssuerParts<'run, 'held, A, S, K, F>,
    link: Link<'run, S, K, F>,
    rows: Vec<Row<'run, S, K, F>>,
}
pub struct Socket<'run, S: measured_server::Primitives, K: nk::Primitives, F: Handler> {
    inner: CertifiedSocket<'run, S, K, F>,
}
pub fn with_live<
    'run,
    A,
    S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
    K: nk::Primitives,
    F: Handler,
    L: Split,
    T,
>(
    factory: owned::SourceFactory<'run>,
    members: Vec<bool>,
    release: L,
    build: impl FnOnce(Port<'run, S, K, F, L>) -> A,
    test: impl for<'held> FnOnce(&mut Live<'run, 'held, A, S, K, F>) -> T,
) -> T {
    let link = Rc::new(RefCell::new(Mail::new()));
    let app = build(Port {
        link: link.clone(),
        keys: BTreeMap::new(),
        release,
    });
    let mut registry = Enrollments::new(app, members);
    let parts = registry.lend_issuer(factory);
    test(&mut Live {
        parts,
        link,
        rows: Vec::new(),
    })
}
struct Writes<T>(T);
impl<T: FnMut(Option<&[u8]>) -> bool> Io for Writes<T> {
    fn read_exact(&mut self, _: &mut [u8]) -> bool {
        unreachable!()
    }
    fn write_all(&mut self, b: &[u8]) -> bool {
        (self.0)(Some(b))
    }
    fn flush(&mut self) -> bool {
        (self.0)(None)
    }
}
impl<
        'run,
        'a,
        'p,
        'm,
        'w,
        C: client::Primitives,
        V: measured_server::Primitives,
        D: ModelDigest,
        H: Checkpoint,
        P: PrivatePort<H>,
        S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
        K: nk::Primitives,
        F: Handler,
        L: Split,
    >
    Live<'run, 'a, Sessions<'p, C, Port<'run, S, K, F, L>, Profile<'m, 'w, V, D>, H, P>, S, K, F>
{
    pub fn issue_with<T>(
        &mut self,
        owner: usize,
        ep: measured::Epoch<S>,
        k: K,
        handler: F,
        challenge: [u8; 32],
        host: &mut impl Host,
        enrolled: impl FnOnce(&owned::SourceSeat<'run>, owned::SourcePeer<'run, K>, &[u8]) -> T,
    ) -> Option<(usize, T)> {
        let (queued, peer) = self
            .parts
            .allocate_external(owner, ep, k, handler, challenge)?;
        assert!(self.link.borrow_mut().arm_issue(queued));
        let (reply, slot) = self.parts.issue_slot(challenge);
        let (Some((ctx, Answer::Ready(wire))), Some(slot)) = (reply, slot) else {
            self.link.borrow_mut().clear();
            return None;
        };
        assert_eq!(slot, self.rows.len());
        self.rows.push(Row::Closed);
        let receipt = self.link.borrow_mut().take_issue(ctx, &wire);
        self.link.borrow_mut().clear();
        let (seat, writing) = receipt?;
        let mut sent = Vec::new();
        let mut io = Writes(|arg: Option<&[u8]>| match arg {
            Some(b) => {
                let (n, ok) = host.write(b);
                assert!(n <= b.len() && (!ok || n == b.len()));
                sent.extend_from_slice(&b[..n]);
                ok
            }
            None => host.flush(),
        });
        let Some(opened) = writing.write(&mut io) else {
            self.parts.reserve_origin(slot, seat)?;
            return None;
        };
        assert_eq!(sent, frame(&wire));
        let output = enrolled(&seat, peer, &wire);
        let reserved = self.parts.reserve_origin(slot, seat)?;
        self.rows[slot] = Row::Offered(ctx, reserved, opened);
        Some((slot, output))
    }
    pub fn prepare_peer(&mut self, slot: usize, first: [u8; 48]) -> bool {
        let Some(row) = self.rows.get_mut(slot) else {
            return false;
        };
        if !matches!(row, Row::Offered(..)) {
            return false;
        }
        let Row::Offered(ctx, seat, offered) = std::mem::replace(row, Row::Closed) else {
            unreachable!()
        };
        assert!(self.link.borrow_mut().arm_peer(ctx, offered));
        let result = self.parts.scheduler().peer(ctx, first);
        let pending = self.link.borrow_mut().take_second(ctx);
        self.link.borrow_mut().clear();
        if let (Outcome::Published, Some(second)) = (result, pending) {
            self.rows[slot] = Row::Prepared(ctx, seat, second);
            true
        } else {
            false
        }
    }
    pub fn publish(
        &mut self,
        slot: usize,
        host: &mut impl Host,
        defer_successful_flush: bool,
    ) -> bool {
        let Some(row) = self.rows.get_mut(slot) else {
            return false;
        };
        if !matches!(row, Row::Prepared(..)) {
            return false;
        }
        let Row::Prepared(ctx, seat, pending) = std::mem::replace(row, Row::Closed) else {
            unreachable!()
        };
        let mut deferred = false;
        let mut io = Writes(|arg: Option<&[u8]>| match arg {
            Some(b) => {
                let (n, ok) = host.write(b);
                assert!(n <= b.len() && (!ok || n == b.len()));
                assert_eq!(self.parts.scheduler().second_bytes(ctx, n), b[..n]);
                assert!(self.parts.scheduler().second_return(ctx, ok));
                ok
            }
            None => {
                let ok = host.flush();
                if defer_successful_flush && ok {
                    deferred = true;
                } else {
                    assert!(self.parts.scheduler().second_return(ctx, ok));
                }
                ok
            }
        });
        let Some(done) = pending.write(&mut io) else {
            return false;
        };
        let Some(bound) = self.parts.certify_origin(seat, done) else {
            return false;
        };
        self.rows[slot] = Row::Bound(ctx, deferred, bound);
        true
    }
    pub fn return_flush(&mut self, slot: usize) -> bool {
        let Some(Row::Bound(ctx, pending, _)) = self.rows.get_mut(slot) else {
            return false;
        };
        if !*pending {
            return false;
        }
        assert!(self.parts.scheduler().second_return(*ctx, true));
        *pending = false;
        true
    }
    pub fn claim(&mut self, slot: usize) -> Option<Socket<'run, S, K, F>> {
        let row = self.rows.get_mut(slot)?;
        if !matches!(row, Row::Bound(..)) {
            return None;
        }
        let Row::Bound(ctx, deferred, bound) = std::mem::replace(row, Row::Closed) else {
            unreachable!()
        };
        match self.parts.take_certified(bound) {
            SourceClaim::Deferred(kept) => {
                self.rows[slot] = Row::Bound(ctx, deferred, kept);
                None
            }
            SourceClaim::Ready(inner) => {
                assert!(!deferred);
                Some(Socket { inner })
            }
        }
    }
}
impl<
        'run,
        S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
        K: nk::Primitives,
        F: Handler,
    > Socket<'run, S, K, F>
{
    // Drive the certified peer and its addressed writer/receipt in the ordinary test crate.
    pub fn transact<
        A: nk::Primitives,
        T: nk::Primitives,
        D: external_continuation::application_lane::Digest,
    >(
        mut self,
        primitive: A,
        ticket: owned::Ticket<T>,
        digest: impl FnOnce(&[u8]) -> [u8; 32],
    ) -> Option<(Vec<u8>, bool)> {
        use external_continuation::application_frame::{ReadStatus, Transfer, WriteStatus};
        let packet = frame(ticket.ciphertext());
        let mut at = 0;
        while let ReadStatus::Need(n) = self.inner.read_status() {
            let count = n.min(5);
            if at + count > packet.len() {
                return None;
            }
            if !self.inner.read(Transfer::Progress(&packet[at..at + count])) {
                return None;
            }
            at += count;
        }
        if at != packet.len() {
            return None;
        }
        let mut output = self.inner.answer(primitive, ticket).0?;
        let mut written = Vec::new();
        while output.status() == WriteStatus::Pending {
            let n = output.pending().len().min(7);
            written.extend(output.advance(Transfer::Progress(n)));
        }
        let mut receipt = output.finish(true)?;
        let body = written.get(4..)?;
        let sum = digest(body);
        if !receipt.read(Transfer::Progress(&32u32.to_be_bytes()))
            || !receipt.read(Transfer::Progress(&sum))
        {
            return None;
        }
        Some((written, receipt.accept::<D>()))
    }
}
