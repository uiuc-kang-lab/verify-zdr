//! Test-only observation of initialized key bytes immediately BEFORE allocator
//! deallocation. Never reads freed memory, struct padding, or production secrets.
use snow::{
    params::{CipherChoice, DHChoice},
    resolvers::{CryptoResolver, DefaultResolver},
};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst},
        Mutex,
    },
};

struct ObservingAllocator;
static KEY_ADDRESS: AtomicUsize = AtomicUsize::new(0);
static KEY_LENGTH: AtomicUsize = AtomicUsize::new(0);
static OBSERVED: AtomicBool = AtomicBool::new(false);
static CLEARED: AtomicBool = AtomicBool::new(false);
static ONE_OBSERVER: Mutex<()> = Mutex::new(());

// SAFETY: allocations are delegated without changing pointer/layout semantics.
// The observer only examines an explicitly armed, initialized byte-array range,
// while the allocation is still live, and allocates nothing in this callback.
unsafe impl GlobalAlloc for ObservingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forward the allocator's valid layout unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        let address = KEY_ADDRESS.load(SeqCst);
        let length = KEY_LENGTH.load(SeqCst);
        let allocation = pointer as usize;
        if address != 0
            && address >= allocation
            && address.saturating_add(length) <= allocation.saturating_add(layout.size())
        {
            KEY_ADDRESS.store(0, SeqCst);
            // SAFETY: each test arms only known initialized key bytes. Their
            // allocation is the one currently being freed, and System.dealloc
            // has not yet been called. No other bytes/padding are inspected.
            let bytes = unsafe { std::slice::from_raw_parts(address as *const u8, length) };
            CLEARED.store(bytes.iter().all(|byte| *byte == 0), SeqCst);
            OBSERVED.store(true, SeqCst);
        }
        // SAFETY: forward the original allocation pointer/layout exactly once.
        unsafe { System.dealloc(pointer, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: ObservingAllocator = ObservingAllocator;

fn observe_clear_before_free(address: *const u8, length: usize, release: impl FnOnce()) -> bool {
    let _guard = ONE_OBSERVER.lock().unwrap();
    OBSERVED.store(false, SeqCst);
    CLEARED.store(false, SeqCst);
    KEY_LENGTH.store(length, SeqCst);
    KEY_ADDRESS.store(address as usize, SeqCst);
    release();
    KEY_ADDRESS.store(0, SeqCst);
    assert!(
        OBSERVED.load(SeqCst),
        "tracked key allocation was not freed"
    );
    CLEARED.load(SeqCst)
}

fn expect_clear_before_free(address: *const u8, length: usize, release: impl FnOnce()) {
    assert!(
        observe_clear_before_free(address, length, release),
        "key bytes reached dealloc without being wiped"
    );
}

#[test]
fn allocator_observer_detects_an_unwiped_control() {
    let control = vec![0xa5; 32];
    let address = control.as_ptr();
    let length = control.len();
    assert!(!observe_clear_before_free(address, length, || drop(
        control
    )));
}

#[test]
fn generated_keypair_private_allocation_is_wiped_on_drop() {
    let builder = snow::Builder::new("Noise_NK_25519_ChaChaPoly_SHA256".parse().unwrap());
    let pair = builder.generate_keypair().unwrap();
    assert!(pair.private.iter().any(|byte| *byte != 0));
    let address = pair.private.as_ptr();
    let length = pair.private.len();
    expect_clear_before_free(address, length, || drop(pair));
}

#[test]
fn default_dh_private_key_is_wiped_before_box_free() {
    let mut dh = DefaultResolver.resolve_dh(&DHChoice::Curve25519).unwrap();
    dh.set(&[0x73; 32]);
    assert_eq!(dh.privkey(), &[0x73; 32]);
    let address = dh.privkey().as_ptr();
    let length = dh.privkey().len();
    expect_clear_before_free(address, length, || drop(dh));
}

#[test]
fn default_chacha_key_is_wiped_before_box_free() {
    let mut cipher = DefaultResolver
        .resolve_cipher(&CipherChoice::ChaChaPoly)
        .unwrap();
    cipher.set(&[0x37; 32]);
    // Audited pinned resolver type CipherChaChaPoly consists ONLY of
    // Zeroizing<[u8; 32]>. These size/alignment assertions enforce the absence
    // of padding or other fields before the observer reads that exact array.
    assert_eq!(std::mem::size_of_val(&*cipher), 32);
    assert_eq!(std::mem::align_of_val(&*cipher), 1);
    let address = (&*cipher as *const dyn snow::types::Cipher).cast::<u8>();
    expect_clear_before_free(address, 32, || drop(cipher));
}

fn hex(value: &str) -> Vec<u8> {
    assert_eq!(value.len() % 2, 0);
    (0..value.len())
        .step_by(2)
        .map(|index| u8::from_str_radix(&value[index..index + 2], 16).unwrap())
        .collect()
}

#[test]
fn x25519_matches_upstream_known_answer() {
    // The upstream Snow curve25519 known-answer fixture (draft-curves-10).
    let mut dh = DefaultResolver.resolve_dh(&DHChoice::Curve25519).unwrap();
    dh.set(&hex(
        "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
    ));
    let public = hex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c");
    let mut output = [0; 32];
    dh.dh(&public, &mut output).unwrap();
    assert_eq!(
        output.as_slice(),
        hex("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")
    );
}

#[test]
fn complete_nk_handshake_and_transport_match_upstream_vector() {
    // Exact Noise_NK_25519_ChaChaPoly_SHA256 fixture from the preserved upstream
    // tests/vectors/cacophony.txt; covers DH, HMAC/HKDF, split and both ciphers.
    let ie = hex("893e28b9dc6ca8d611ab664754b8ceb7bac5117349a4439a6b0569da977c464a");
    let rs = hex("4a3acbfdb163dec651dfa3194dece676d437029c62a408b4c5ea9114246e4893");
    let re = hex("bbdb4cdbd309f1a1f2e1456967fe288cadd6f712d65dc7b7793d5e63da6b375b");
    let rp = hex("31e0303fd6418d2f8c0e78b91f22e8caed0fbe48656dcf4767e4834f701b8f62");
    let prologue = hex("4a6f686e2047616c74");
    let mut initiator = snow::Builder::new("Noise_NK_25519_ChaChaPoly_SHA256".parse().unwrap())
        .fixed_ephemeral_key_for_testing_only(&ie)
        .remote_public_key(&rp)
        .unwrap()
        .prologue(&prologue)
        .unwrap()
        .build_initiator()
        .unwrap();
    let mut responder = snow::Builder::new("Noise_NK_25519_ChaChaPoly_SHA256".parse().unwrap())
        .fixed_ephemeral_key_for_testing_only(&re)
        .local_private_key(&rs)
        .unwrap()
        .prologue(&prologue)
        .unwrap()
        .build_responder()
        .unwrap();
    let mut message = [0; 128];
    let mut plaintext = [0; 128];
    let input = hex("4c756477696720766f6e204d69736573");
    let count = initiator.write_message(&input, &mut message).unwrap();
    assert_eq!(&message[..count], hex("ca35def5ae56cec33dc2036731ab14896bc4c75dbb07a61f879f8e3afa4c79448134d00711fdb390a0d178fa008f6d47d2891e5ea18ae136c3b4c23ac384efb0"));
    let decoded = responder
        .read_message(&message[..count], &mut plaintext)
        .unwrap();
    assert_eq!(&plaintext[..decoded], input);
    let input = hex("4d757272617920526f746862617264");
    let count = responder.write_message(&input, &mut message).unwrap();
    assert_eq!(&message[..count], hex("95ebc60d2b1fa672c1f46a8aa265ef51bfe38e7ccb39ec5be34069f1448088438ea16e3701bc0d77744f117bee22451c9afa7f4cdbbcff00c04a8ee0913c88"));
    let decoded = initiator
        .read_message(&message[..count], &mut plaintext)
        .unwrap();
    assert_eq!(&plaintext[..decoded], input);
    let hash = hex("2efa38a9c7c93ac98f3a097af25c2f58b9e7673787717bc27e98827118c2c1a5");
    assert_eq!(initiator.get_handshake_hash(), hash);
    assert_eq!(responder.get_handshake_hash(), hash);
    let mut initiator = initiator.into_transport_mode().unwrap();
    let mut responder = responder.into_transport_mode().unwrap();
    for (from_initiator, input, expected) in [
        (
            true,
            "462e20412e20486179656b",
            "a62de29ce27cb80245d440d986ed816c156e9d757d7008df2198b0",
        ),
        (
            false,
            "4361726c204d656e676572",
            "174a35f11c689f4530d7208618e0564ae12f2f50ba8eb4df5382ff",
        ),
        (
            true,
            "4a65616e2d426170746973746520536179",
            "337e475ebb8eae60f91974c4e455a5af38d1d8628d1803b160d60442874b0a1777",
        ),
        (
            false,
            "457567656e2042f6686d20766f6e2042617765726b",
            "047e80e060b7bb08b53c5a23dfe9920cae135b9d1dc6302fc475003062723700366346ac9d",
        ),
    ] {
        let (sender, receiver) = if from_initiator {
            (&mut initiator, &mut responder)
        } else {
            (&mut responder, &mut initiator)
        };
        let input = hex(input);
        let count = sender.write_message(&input, &mut message).unwrap();
        assert_eq!(&message[..count], hex(expected));
        let decoded = receiver
            .read_message(&message[..count], &mut plaintext)
            .unwrap();
        assert_eq!(&plaintext[..decoded], input);
    }
}
