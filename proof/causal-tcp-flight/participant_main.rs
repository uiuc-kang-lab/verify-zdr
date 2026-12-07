extern crate confined_boundary as core_proof;
use core_proof::causal_participant::{self, Chunk, Stream};
use core_proof::observer::Route;
use snow::params::{CipherChoice, DHChoice, HashChoice};
use snow::resolvers::{CryptoResolver, DefaultResolver};
use snow::types::{Cipher, Dh, Hash, Random};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

mod memory;
mod noise;

// This participant has exactly the enrolled simulator inputs. An accidental
// implicit RNG request from the sender path terminates the fixture.
struct Enrolled;
impl Random for Enrolled {
    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), snow::Error> {
        panic!("unexpected random draw")
    }
}
impl CryptoResolver for Enrolled {
    fn resolve_rng(&self) -> Option<Box<dyn Random>> { Some(Box::new(Enrolled)) }
    fn resolve_dh(&self, n: &DHChoice) -> Option<Box<dyn Dh>> { DefaultResolver.resolve_dh(n) }
    fn resolve_hash(&self, n: &HashChoice) -> Option<Box<dyn Hash>> { DefaultResolver.resolve_hash(n) }
    fn resolve_cipher(&self, n: &CipherChoice) -> Option<Box<dyn Cipher>> { DefaultResolver.resolve_cipher(n) }
}

enum Owner {
    Bound { secret: [u8;32], ephemeral: [u8;32], binding: [u8;32] },
    Ready(Stream),
    Rejected,
    Stopped,
}

fn bytes(hex: &str, n: usize) -> Option<Vec<u8>> {
    if hex.len() != 2*n || !hex.as_bytes().iter().all(u8::is_ascii_hexdigit) { return None; }
    (0..n).map(|i| u8::from_str_radix(&hex[2*i..2*i+2], 16).ok()).collect()
}
fn key(hex: &str) -> Option<[u8;32]> { bytes(hex,32)?.try_into().ok() }
fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(2 * bytes.len());
    for byte in bytes { write!(out, "{byte:02x}").unwrap(); }
    out
}

fn turn(owners: &mut BTreeMap<u8, Owner>, line: &str) -> String {
    let mut words = line.split_ascii_whitespace();
    let cmd = words.next().unwrap_or("");
    let Some(id) = words.next().and_then(|x| x.parse::<u8>().ok()) else { return "ERROR -".into(); };
    let rest: Vec<_> = words.collect();
    let error = format!("ERROR {id}");
    if let ("BEGIN", [s,e,b]) = (cmd, rest.as_slice()) {
        if owners.contains_key(&id) { return error; }
        let (Some(secret), Some(ephemeral), Some(binding)) = (key(s), key(e), key(b)) else {return error;};
        owners.insert(id, Owner::Bound {secret, ephemeral, binding});
        return format!("BOUND {id}");
    }
    let Some(owner) = owners.get_mut(&id) else {return error;};
    match (cmd, rest.as_slice()) {
        ("FIRST", [arg]) => {
            let Owner::Bound {secret, ephemeral, binding} = owner else {return error;};
            let mut primitives = noise::Primitives::new(Box::new(Enrolled)).expect("selected Snow resolver");
            let next = bytes(arg,52).and_then(|first| causal_participant::accept(
                &mut primitives, secret, ephemeral, binding, &first, Route {id:id as usize,to_service:false}
            ));
            if let Some(stream) = next {
                *owner = Owner::Ready(stream);
                format!("READY {id}")
            } else {
                *owner = Owner::Rejected;
                format!("REJECTED {id}")
            }
        }
        ("TAKE", [arg]) => {
            let Ok(demand) = arg.parse::<usize>() else {return error;};
            match owner {
                Owner::Stopped => format!("STOPPED {id}"),
                Owner::Ready(stream) => match stream.take(demand) {
                    Chunk::Data(chunk) => format!("DATA {id} {}",hex(&chunk)),
                    Chunk::Stopped => format!("STOPPED {id}"),
                    Chunk::Done => format!("DONE {id}"),
                    Chunk::Invalid => error,
                },
                _ => error,
            }
        }
        ("STOP", []) => {
            match owner {
                Owner::Rejected => return error,
                Owner::Ready(stream) => stream.stop(),
                Owner::Bound {..} => *owner = Owner::Stopped,
                Owner::Stopped => {},
            }
            format!("STOPPED {id}")
        }
        _ => error,
    }
}
fn main() -> io::Result<()> {
    let mut owners = BTreeMap::new();
    let mut output = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        writeln!(output, "{}", turn(&mut owners, &line?))?;
        output.flush()?;
    }
    Ok(())
}
