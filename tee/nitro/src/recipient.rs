//! One protected slot transfer between two independently authorized measured guests.
//! The caller supplies a transaction identity from its authenticated application context.
//! The sender must assemble the real slots locally. A host-controlled quote interface
//! or host-supplied plaintext would violate the sender enrollment contract.
use confined_tee::{
    channel::{
        ClientStart, EvidenceProvider, EvidenceVerifier, ResponseStatus, ServerHandshake,
        ServiceConfig, ServiceError, MAX_EVIDENCE_BYTES, MAX_OFFER_BYTES,
    },
    policy::{DeploymentIdentity, Policy},
};
use sha2::{Digest, Sha256};
use snow::resolvers::BoxedCryptoResolver;
use std::io::{self, Read, Write};

pub const SLOT_BYTES: usize = 4 * 1120;
pub const CIPHER_BYTES: usize = 9 + SLOT_BYTES + 16;
pub const CHANNEL: ServiceConfig = ServiceConfig {
    max_request_bytes: SLOT_BYTES as u32,
    max_response_bytes: 1,
};
const ACK: u8 = 1;
const ACK_BYTES: usize = 10 + 1 + 16;

pub fn sender_binding(
    deployment: &[u8; 32],
    epoch: &[u8; 32],
    challenge: &[u8; 32],
    offer: &[u8],
    first: &[u8; 48],
    second: &[u8; 48],
    cipher: &[u8; CIPHER_BYTES],
) -> io::Result<[u8; 32]> {
    if offer.is_empty() || offer.len() > MAX_OFFER_BYTES {
        return Err(invalid());
    }
    let mut hash = Sha256::new();
    hash.update(b"fv-zdr/recipient-slots/sender/v1\0");
    hash.update(deployment);
    hash.update(epoch);
    hash.update(challenge);
    hash.update((offer.len() as u32).to_be_bytes());
    hash.update(offer);
    hash.update(first);
    hash.update(second);
    hash.update(cipher);
    Ok(hash.finalize().into())
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "recipient transaction failed")
}
fn read_fixed<const N: usize>(s: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    s.read_exact(&mut bytes)?;
    Ok(bytes)
}
fn read_document(s: &mut impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let length = u32::from_be_bytes(read_fixed(s)?) as usize;
    if length == 0 || length > limit {
        return Err(invalid());
    }
    let mut document = vec![0; length];
    s.read_exact(&mut document)?;
    Ok(document)
}
fn write_document(s: &mut impl Write, bytes: &[u8], limit: usize) -> io::Result<()> {
    if bytes.is_empty() || bytes.len() > limit {
        return Err(invalid());
    }
    s.write_all(&(bytes.len() as u32).to_be_bytes())?;
    s.write_all(bytes)
}

// All fields except slots are public. The verifier, issuer and resolver must be
// provided by the measured guest and its configured authority.
pub fn send(
    stream: &mut (impl Read + Write),
    recipient_policy: &Policy,
    sender_identity: &DeploymentIdentity,
    epoch: &[u8; 32],
    slots: &[u8; SLOT_BYTES],
    issuer: &mut impl EvidenceProvider,
    verifier: &mut impl EvidenceVerifier,
    resolver: BoxedCryptoResolver,
) -> io::Result<()> {
    if recipient_policy.deployment.configuration != CHANNEL.digest() {
        return Err(invalid());
    }
    let start = ClientStart::new(resolver).map_err(|_| invalid())?;
    let challenge = start.challenge();
    stream.write_all(&challenge)?;
    stream.flush()?;
    let offer = read_document(stream, MAX_OFFER_BYTES)?;
    let (handshake, first) = start
        .accept(&offer, recipient_policy, verifier)
        .map_err(|_| invalid())?;
    let first: [u8; 48] = first.try_into().map_err(|_| invalid())?;
    stream.write_all(&first)?;
    stream.flush()?;
    let second = read_fixed(stream)?;
    let session = handshake.finish(&second).map_err(|_| invalid())?;
    let (awaiting, encrypted) = session.request(0, slots).map_err(|_| invalid())?;
    let cipher = encrypted.as_slice().try_into().map_err(|_| invalid())?;
    let binding = sender_binding(
        &sender_identity.digest(),
        epoch,
        &challenge,
        &offer,
        &first,
        &second,
        cipher,
    )?;
    let document = issuer.evidence(binding).map_err(|_| invalid())?;
    stream.write_all(cipher)?;
    write_document(stream, &document, MAX_EVIDENCE_BYTES)?;
    stream.flush()?;
    let receipt = awaiting
        .finish(&read_fixed::<ACK_BYTES>(stream)?)
        .map_err(|_| invalid())?;
    if receipt.status() != ResponseStatus::Complete || receipt.body() != [ACK] {
        return Err(invalid());
    }
    Ok(())
}

pub fn receive(
    stream: &mut (impl Read + Write),
    recipient_identity: &DeploymentIdentity,
    sender_policy: &Policy,
    epoch: &[u8; 32],
    issuer: &mut impl EvidenceProvider,
    verifier: &mut impl EvidenceVerifier,
    resolver: BoxedCryptoResolver,
    accept_slots: impl FnOnce(&[u8; SLOT_BYTES]) -> io::Result<()>,
) -> io::Result<()> {
    let challenge = read_fixed(stream)?;
    let (handshake, offer) = ServerHandshake::begin(
        challenge,
        recipient_identity.clone(),
        CHANNEL,
        issuer,
        resolver,
    )
    .map_err(|_| invalid())?;
    write_document(stream, &offer, MAX_OFFER_BYTES)?;
    stream.flush()?;
    let first = read_fixed(stream)?;
    let (session, second) = handshake.finish(&first).map_err(|_| invalid())?;
    let second: [u8; 48] = second.try_into().map_err(|_| invalid())?;
    stream.write_all(&second)?;
    stream.flush()?;
    let cipher = read_fixed(stream)?;
    let document = read_document(stream, MAX_EVIDENCE_BYTES)?;
    let binding = sender_binding(
        &sender_policy.deployment.digest(),
        epoch,
        &challenge,
        &offer,
        &first,
        &second,
        &cipher,
    )?;
    let claims = verifier.verify(&document).map_err(|_| invalid())?;
    sender_policy
        .verify(&claims, &sender_policy.deployment, &binding)
        .map_err(|_| invalid())?;

    let mut accepted = false;
    let receipt = session
        .handle(&cipher, |request, response| {
            let slots = request.try_into().map_err(|_| ServiceError::Rejected)?;
            accept_slots(slots).map_err(|_| ServiceError::Rejected)?;
            accepted = true;
            response[0] = ACK;
            Ok(1)
        })
        .map_err(|_| invalid())?;
    if !accepted || receipt.len() != ACK_BYTES {
        return Err(invalid());
    }
    stream.write_all(&receipt)?;
    stream.flush()
}

#[cfg(all(target_os = "linux", feature = "client"))]
pub fn send_guest(
    stream: &mut (impl Read + Write),
    recipient: &Policy,
    sender: &DeploymentIdentity,
    epoch: &[u8; 32],
    slots: &[u8; SLOT_BYTES],
) -> io::Result<()> {
    use crate::nsm::{Nsm, NsmResolver};
    send(
        stream,
        recipient,
        sender,
        epoch,
        slots,
        &mut Nsm::open().map_err(|_| invalid())?,
        &mut crate::verify::NitroVerifier,
        Box::new(NsmResolver),
    )
}

#[cfg(all(target_os = "linux", feature = "client"))]
pub fn receive_guest(
    stream: &mut (impl Read + Write),
    recipient: &DeploymentIdentity,
    sender: &Policy,
    epoch: &[u8; 32],
    accept_slots: impl FnOnce(&[u8; SLOT_BYTES]) -> io::Result<()>,
) -> io::Result<()> {
    use crate::nsm::{Nsm, NsmResolver};
    receive(
        stream,
        recipient,
        sender,
        epoch,
        &mut Nsm::open().map_err(|_| invalid())?,
        &mut crate::verify::NitroVerifier,
        Box::new(NsmResolver),
        |slots| {
            validate_slots(slots, false)?;
            accept_slots(slots)
        },
    )
}

/// Roles of the single enrolled guest executable. The deployment identities
/// bind distinct roles even though they have the same boot measurement.
#[derive(Clone, Copy)]
pub enum GuestRole {
    Origin,
    Recipient,
}

pub fn common_guest_policy(
    pcrs: &[[u8; 48]; 3],
    executable: [u8; 32],
    role: GuestRole,
) -> io::Result<Policy> {
    if pcrs.contains(&[0; 48]) {
        return Err(invalid());
    }
    let role_label: &[u8] = match role {
        GuestRole::Origin => b"fv-zdr/recipient-slots/origin/v1",
        GuestRole::Recipient => b"fv-zdr/recipient-slots/recipient/v1",
    };
    Ok(Policy {
        platform: crate::config::PLATFORM.to_owned(),
        measurement: crate::config::measurement(pcrs),
        deployment: DeploymentIdentity {
            executable,
            model: Sha256::digest(b"fv-zdr/recipient-slots/guest/v1").into(),
            tokenizer: Sha256::digest(role_label).into(),
            configuration: CHANNEL.digest(),
        },
    })
}

#[cfg(target_os = "linux")]
pub fn self_guest_policies() -> io::Result<(Policy, Policy)> {
    // procfs is provided by the enrolled guest kernel; this is the active
    // executable rather than a separately supplied pathname/manifest.
    let mut executable = std::fs::File::open("/proc/self/exe")?;
    let mut hash = Sha256::new();
    io::copy(&mut executable, &mut hash)?;
    let digest = hash.finalize().into();
    let pcrs = crate::nsm::Nsm::open()
        .map_err(|_| invalid())?
        .locked_boot_pcrs()
        .map_err(|_| invalid())?;
    Ok((
        common_guest_policy(&pcrs, digest, GuestRole::Origin)?,
        common_guest_policy(&pcrs, digest, GuestRole::Recipient)?,
    ))
}

/// Generate exactly once in trusted guest init. Supply to both owners solely
/// over inherited guest-private state or descriptors. Never accept a host epoch.
#[cfg(target_os = "linux")]
pub fn fresh_guest_epoch() -> io::Result<zeroize::Zeroizing<[u8; 32]>> {
    use snow::types::Random;
    let mut epoch = zeroize::Zeroizing::new([0u8; 32]);
    crate::nsm::Nsm::open()
        .map_err(|_| invalid())?
        .try_fill_bytes(&mut *epoch)
        .map_err(|_| invalid())?;
    Ok(epoch)
}

/// Validate the fixed x86-64 four-read ABI in protected memory. Public demand
/// and buffer sizes determine the loop bounds, including for an empty answer.
pub fn validate_slots(slots: &[u8; SLOT_BYTES], count_before_wait: bool) -> io::Result<()> {
    const SIZE: usize = 1120;
    const DEMANDS: [u64; 4] = [1, 3, 1024, 1024];
    let load64 = |s: &[u8], i| u64::from_le_bytes(s[i..i + 8].try_into().unwrap());
    let load32 = |s: &[u8], i| u32::from_le_bytes(s[i..i + 4].try_into().unwrap());
    let mut valid = true;
    let mut total = 0u64;
    for (slot, demand) in slots.chunks_exact(SIZE).zip(DEMANDS) {
        let used = load64(slot, 1088);
        valid &= used <= demand;
        total += used.min(demand);
    }
    valid &= total <= 1024;
    let mut previous_clock = 0u128;
    let mut cursor = 0u64;
    let mut previous_written = 0u64;
    let mut hung_up = false;
    for (slot, demand) in slots.chunks_exact(SIZE).zip(DEMANDS) {
        let used = load64(slot, 1088);
        let expected = demand.min(total - cursor);
        valid &= used == expected;
        for (offset, byte) in slot[..1024].iter().enumerate() {
            valid &= ((offset as u64) < used) | (*byte == 0);
        }
        for i in [1024, 1040, 1056, 1072] {
            let seconds = load64(slot, i);
            let nanos = load64(slot, i + 8);
            if i == 1024 && !count_before_wait {
                valid &= (seconds | nanos) == 0;
            } else {
                let stamp = (seconds as u128) * 1_000_000_000 + (nanos as u128);
                valid &= (seconds <= i64::MAX as u64)
                    & (nanos < 1_000_000_000)
                    & (stamp >= previous_clock);
                previous_clock = stamp;
            }
        }
        let queued = load32(slot, 1096) as u64;
        if count_before_wait {
            let written = cursor + queued;
            valid &= (written >= previous_written)
                & (written <= total)
                & (!hung_up | (written == total));
            previous_written = written;
        } else {
            valid &= (queued == 0) & (load32(slot, 1112) == 0);
        }
        let mask = u16::from_le_bytes(slot[1100..1102].try_into().unwrap());
        let hup = mask & 16 != 0;
        valid &= (!hung_up | hup) & ((used != 0) | hup);
        valid &= mask == (u16::from(used != 0) | (u16::from(hup) << 4));
        // All ABI padding was zeroed before the four native calls.
        valid &= slot[1102..1104] == [0; 2];
        valid &= slot[1116..1120] == [0; 4];
        hung_up = hup;
        cursor += used.min(demand);
    }
    if !valid {
        return Err(invalid());
    }
    Ok(())
}

/// Public completion statement. The fixed-width transaction identifier must
/// describe independently agreed public inputs, never the private slots or a
/// hash of a guessable answer. The verifier supplies its own fresh challenge.
pub fn completion_binding(challenge: &[u8; 32], transaction: &[u8; 32]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"fv-zdr/recipient-slots/accepted/v1\0");
    hash.update(challenge);
    hash.update(transaction);
    hash.finalize().into()
}

pub const SERVICE_OFFER_SIZES: std::ops::RangeInclusive<usize> = 177..=12438;

/// Bind the first two public frames seen on the guest client's own connection.
pub fn service_offer_binding(challenge: &[u8; 32], offer: &[u8]) -> io::Result<[u8; 32]> {
    if !SERVICE_OFFER_SIZES.contains(&offer.len()) {
        return Err(invalid());
    }
    let mut hash = Sha256::new();
    hash.update(b"fv-zdr/recipient-slots/service-offer/v1\0");
    hash.update(challenge);
    hash.update((offer.len() as u32).to_be_bytes());
    hash.update(offer);
    Ok(hash.finalize().into())
}

pub fn completion_binding_v2(challenge: &[u8; 32], transaction: &[u8; 32], service: &[u8; 32]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"fv-zdr/recipient-slots/accepted/v2\0");
    hash.update(challenge);
    hash.update(transaction);
    hash.update(service);
    hash.finalize().into()
}

/// Called by measured init only after the addressed child's verified exit and
/// authenticated acceptance. The Nitro verifier must pin the init's image.
/// NSM signs the binding; it cannot enforce the application call-site ordering.
#[cfg(target_os = "linux")]
pub fn completion_guest(challenge: &[u8; 32], transaction: &[u8; 32], service: &[u8; 32]) -> io::Result<Vec<u8>> {
    crate::nsm::Nsm::open()
        .map_err(|_| invalid())?
        .evidence(completion_binding_v2(challenge, transaction, service))
        .map_err(|_| invalid())
}
