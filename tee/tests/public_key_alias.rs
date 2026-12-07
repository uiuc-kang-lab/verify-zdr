use confined_boundary::noise_nk::Primitives as _;
use confined_tee::noise::{Primitives, Secret};
use snow::resolvers::DefaultResolver;

const ORDER_OFFSET: u128 = 27_742_317_777_372_353_535_851_937_790_883_648_493;

fn clamped_scalar(index: u128) -> [u8; 32] {
    let mut scalar = [0; 32];
    scalar[..16].copy_from_slice(&(8 * index).to_le_bytes());
    scalar[31] = 0x40;
    scalar
}

#[test]
fn fixed_base_encoding_agrees_on_opposite_signs() {
    let mut primitives = Primitives::new(Box::new(DefaultResolver)).unwrap();
    let mut public = |i| primitives.public(&Secret::from_bytes(&clamped_scalar(i)));
    for i in [0, 1, ORDER_OFFSET / 2, ORDER_OFFSET / 2 + 1, ORDER_OFFSET - 1, ORDER_OFFSET] {
        let other = ORDER_OFFSET - i;
        assert_ne!(clamped_scalar(i), clamped_scalar(other));
        assert_eq!(public(i), public(other));
    }
    assert_ne!(public(0), public(1));
    assert_ne!(public(0), public(ORDER_OFFSET + 1));
}

#[test]
fn all_raw_draws_for_one_scalar_emit_the_same_first_flight() {
    use confined_boundary::noise_nk::{initialize, write_handshake};

    let mut primitives = Primitives::new(Box::new(DefaultResolver)).unwrap();
    let peer = primitives.public(&Secret::from_bytes(&[81; 32]));
    let binding = [43; 32];
    let mut seed = [19; 32];
    let mut reference = snow::Builder::new("Noise_NK_25519_ChaChaPoly_SHA256".parse().unwrap())
        .remote_public_key(&peer)
        .unwrap()
        .fixed_ephemeral_key_for_testing_only(&seed)
        .prologue(&binding)
        .unwrap()
        .build_initiator()
        .unwrap();
    let mut expected = [0; 48];
    assert_eq!(reference.write_message(&[], &mut expected).unwrap(), 48);
    for discarded in 0u8..32 {
        seed[0] = (seed[0] & 248) | (discarded & 7);
        seed[31] = (seed[31] & 63) | ((discarded >> 3) << 6);
        let mut state = initialize(&mut primitives, &binding, &peer);
        let mut actual = [0; 48];
        let secret = Secret::from_bytes(&seed);
        assert!(write_handshake(&mut primitives, &mut state, &secret, &peer, &mut actual));
        assert_eq!(actual, expected);
    }
}

#[test]
fn checked_reader_authenticates_the_complete_responder_flight() {
    use confined_boundary::noise_nk::{hkdf, initialize, protocol_name, read_handshake, write_handshake, Secret as _};

    let mut primitives = Primitives::new(Box::new(DefaultResolver)).unwrap();
    let responder_secret = [83; 32];
    let peer = primitives.public(&Secret::from_bytes(&responder_secret));
    let binding = [45; 32];
    let seed = Secret::from_bytes(&[21; 32]);
    let initiate = |primitives: &mut Primitives| {
        let mut state = initialize(primitives, &binding, &peer);
        let mut packet = [0; 48];
        assert!(write_handshake(primitives, &mut state, &seed, &peer, &mut packet));
        (state, packet)
    };
    let (mut state, first) = initiate(&mut primitives);
    let mut responder = snow::Builder::new("Noise_NK_25519_ChaChaPoly_SHA256".parse().unwrap())
        .local_private_key(&responder_secret)
        .unwrap()
        .fixed_ephemeral_key_for_testing_only(&[47; 32])
        .prologue(&binding)
        .unwrap()
        .build_responder()
        .unwrap();
    assert_eq!(responder.read_message(&first, &mut []).unwrap(), 0);
    let mut reply = [0; 48];
    assert_eq!(responder.write_message(&[], &mut reply).unwrap(), 48);
    assert_eq!(read_handshake(&mut primitives, &mut state, &seed, &reply).unwrap(), reply[..32]);

    // Derive both directions directly from this client's draw and the two
    // peer public keys, then check transport interoperability with Snow.
    let first_dh = primitives.dh(&seed, &peer).unwrap();
    let (ck1, _) = hkdf(&mut primitives, &Secret::from_bytes(&protocol_name()), first_dh.bytes());
    let second_dh = primitives.dh(&seed, reply[..32].try_into().unwrap()).unwrap();
    let (ck2, _) = hkdf(&mut primitives, &ck1, second_dh.bytes());
    let (send_key, receive_key) = hkdf(&mut primitives, &ck2, &[]);
    let mut transport = responder.into_transport_mode().unwrap();
    let mut padded = [0; 29]; // Four-byte inner length, nine-byte record overhead, cap 16.
    padded[..4].copy_from_slice(&12u32.to_be_bytes());
    padded[4] = 1;
    padded[13..16].copy_from_slice(b"abc");
    let mut sealed = [0; 45];
    assert_eq!(primitives.seal(&send_key, 0, &[], &padded, &mut sealed), sealed.len());
    let mut opened = [0; 29];
    assert_eq!(transport.read_message(&sealed, &mut opened).unwrap(), padded.len());
    assert_eq!(opened, padded);

    let count = transport.write_message(b"reply", &mut sealed).unwrap();
    assert_eq!(primitives.open(&receive_key, 0, &[], &sealed[..count], &mut opened), Some(5));
    assert_eq!(&opened[..5], b"reply");

    for index in 0..48 {
        let (mut state, _) = initiate(&mut primitives);
        let mut changed = reply;
        changed[index] ^= 1;
        assert!(read_handshake(&mut primitives, &mut state, &seed, &changed).is_none());
    }
    for size in 0..48 {
        let (mut state, _) = initiate(&mut primitives);
        assert!(read_handshake(&mut primitives, &mut state, &seed, &reply[..size]).is_none());
    }
}
