// The test's raw port owns the only route to the transient command/reply mailbox.
// The network receives only ordinary frames written via HostIo.
use super::*;
use confined_boundary::effects::Io;
use issued_inputs::{Cursor, Fields, Submission as RawSubmission};
use issued_outputs::{Issued, Packet, Reply, Setup, Status};
use query_driver::{Address, Input};
use std::{cell::RefCell, rc::Rc};

pub trait Split {
    fn external(
        &mut self,
        ctx: usize,
        key: &[u8; 32],
        first: &[u8; 48],
        second: &[u8; 48],
    ) -> Status;
}
pub trait Host {
    fn write(&mut self, bytes: &[u8]) -> (usize, bool);
    fn flush(&mut self) -> bool;
}
type B<S, K, F> = Rc<RefCell<Bank<S, K, F>>>;
struct Bank<S: measured_server::Primitives, K: nk::Primitives, F: Handler> {
    enrolled: Option<([u8; 32], owned::Enrolled<S, F>)>,
    offer: Option<owned::PendingOffer<S, F>>,
    offered: Option<(usize, owned::Offered<S, F>)>,
    second: Option<owned::PendingSecond<K, F>>,
}
impl<S: measured_server::Primitives, K: nk::Primitives, F: Handler> Default for Bank<S, K, F> {
    fn default() -> Self {
        Self {
            enrolled: None,
            offer: None,
            offered: None,
            second: None,
        }
    }
}
pub struct Port<S: measured_server::Primitives, K: nk::Primitives, F: Handler, L> {
    bank: B<S, K, F>,
    release: L,
}
fn frame(w: &[u8]) -> Vec<u8> {
    [(w.len() as u32).to_be_bytes().as_slice(), w].concat()
}
impl<
        S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
        K: nk::Primitives,
        F: Handler,
        L: Split,
    > RawPort for Port<S, K, F, L>
{
    fn exchange(&mut self, arg: &RawSubmission<'_>) -> Option<Reply> {
        let mut bank = self.bank.borrow_mut();
        Some(match (arg.port, arg.address, arg.fields) {
            (Input::Start, Address::Root, Fields::Unit) => Reply::Start(
                Setup {
                    hash_key: vec![],
                    profile: vec![],
                    anchor: vec![],
                },
                Cursor::Genesis,
            ),
            (Input::Context, Address::Context(i), Fields::Issue(cursor, ch)) => {
                if cursor
                    != if i == 1 {
                        Cursor::Genesis
                    } else {
                        Cursor::NextResponder(i - 1)
                    }
                {
                    return None;
                }
                let (expected, e) = bank.enrolled.take()?;
                if expected != *ch {
                    return None;
                }
                let Some((offer, pending)) = owned::context_packet(e, ch) else {
                    return Some(Reply::Context(Cursor::NextResponder(i), Issued::Refused));
                };
                bank.offer = Some(pending);
                Reply::Context(
                    Cursor::NextResponder(i),
                    Issued::Ready(frame(ch), frame(&offer)),
                )
            }
            (Input::ResponderFlight, Address::Session(i, 1), Fields::Peer(point, tag)) => {
                let (ctx, offered) = bank.offered.take()?;
                if (ctx as u128) + 1 != i {
                    return None;
                }
                let first: [u8; 48] = [point, tag].concat().try_into().ok()?;
                let key = confined_boundary::offer::decode(offered.offer())?.key;
                let (second, pending) = owned::responder_packet(offered, &first)?;
                let status = self.release.external(ctx, &key, &first, &second);
                bank.second = Some(pending);
                Reply::Second(
                    Packet {
                        point: second[..32].try_into().unwrap(),
                        tag: second[32..].to_vec(),
                        frame: frame(&second),
                    },
                    status,
                )
            }
            _ => return None,
        })
    }
}
pub struct Joined<A, S: measured_server::Primitives, K: nk::Primitives, F: Handler> {
    run: Enrollments<A, S, K, F>,
    bank: B<S, K, F>,
    offered: Vec<Option<owned::Offered<S, F>>>,
}
pub fn create<
    A,
    S: measured_server::Primitives<Handshake = nk::Handshake<K>>,
    K: nk::Primitives,
    F: Handler,
    L: Split,
>(
    members: Vec<bool>,
    release: L,
    build: impl FnOnce(Port<S, K, F, L>) -> A,
) -> Joined<A, S, K, F> {
    let bank = Rc::new(RefCell::new(Bank::default()));
    let app = build(Port {
        bank: bank.clone(),
        release,
    });
    Joined {
        run: Enrollments::new(app, members),
        bank,
        offered: vec![],
    }
}
struct Writes<T>(T);
impl<T: FnMut(Option<&[u8]>) -> bool> Io for Writes<T> {
    fn read_exact(&mut self, _: &mut [u8]) -> bool {
        panic!("unexpected read")
    }
    fn write_all(&mut self, w: &[u8]) -> bool {
        (self.0)(Some(w))
    }
    fn flush(&mut self) -> bool {
        (self.0)(None)
    }
}
impl<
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
    > Joined<Sessions<'p, C, Port<S, K, F, L>, Profile<'m, 'w, V, D>, H, P>, S, K, F>
{
    pub fn issue(
        &mut self,
        owner: usize,
        epoch: measured::Epoch<S>,
        crypto: K,
        function: F,
        nonce: [u8; 32],
        host: &mut impl Host,
    ) -> Option<(usize, owned::Peer<K>)> {
        let (service, peer) = owned::enroll(&mut self.run.roster, owner, epoch, crypto, function)?;
        self.bank.borrow_mut().enrolled = Some((nonce, service));
        let (reply, slot) = self.run.issue(nonce);
        self.bank.borrow_mut().enrolled = None;
        let pending = self.bank.borrow_mut().offer.take();
        let (Some((ctx, Answer::Ready(issued))), Some(slot), Some(pending)) =
            (reply, slot, pending)
        else {
            return None;
        };
        assert_eq!(self.offered.len(), slot);
        self.offered.push(None);
        let mut io = Writes(|w: Option<&[u8]>| match w {
            None => host.flush(),
            Some(b) => {
                let (n, ok) = host.write(b);
                assert!(n <= b.len() && (!ok || n == b.len()));
                ok
            }
        });
        let Some(offer) = pending.write_offer(&mut io) else {
            self.run.rows[slot] = (ctx, Enrollment::Closed);
            return None;
        };
        assert_eq!(offer.offer(), issued);
        self.offered[slot] = Some(offer);
        Some((slot, peer))
    }

    pub fn peer(&mut self, slot: usize, first: [u8; 48], host: &mut impl Host) -> bool {
        let Some(offer) = self.offered.get_mut(slot).and_then(Option::take) else {
            return false;
        };
        let ctx = self.run.rows[slot].0;
        self.run.rows[slot] = (ctx, Enrollment::Closed);
        self.bank.borrow_mut().offered = Some((ctx, offer));
        let result = self.run.peer(ctx, first);
        self.bank.borrow_mut().offered = None;
        let pending = self.bank.borrow_mut().second.take();
        let Some(pending) = pending else {
            return false;
        };
        if result != Outcome::Published {
            return false;
        }
        let external = self.run.app.external_phase(ctx).is_some();
        let mut io = Writes(|w: Option<&[u8]>| match w {
            Some(bytes) => {
                let (n, ok) = host.write(bytes);
                assert!(n <= bytes.len() && (!ok || n == bytes.len()));
                assert_eq!(self.run.second_bytes(ctx, n), bytes[..n]);
                assert!(self.run.second_return(ctx, ok));
                ok
            }
            None => {
                let ok = host.flush();
                assert!(self.run.second_return(ctx, ok));
                ok
            }
        });
        let Some(ready) = pending.write_second(&mut io) else {
            return false;
        };
        if !external {
            return false;
        }
        self.run.rows[slot] = (ctx, Enrollment::Connected(ready));
        true
    }
    pub fn claim(&mut self, slot: usize) -> Option<Handoff<'m, 'w, D, K, F>> {
        self.run.claim(slot)
    }
}
