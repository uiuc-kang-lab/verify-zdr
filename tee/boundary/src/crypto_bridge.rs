//! Checked conversion from combined in-place AEAD buffers to separate Noise
//! input/output buffers. Native AEAD arithmetic and wipe execution are explicit
//! primitive contracts. Allocation and physical erasure use the existing Rust
//! runtime/compiler assumptions; this is not a native cryptography proof.
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq)]
pub enum Call { Encrypt, Decrypt, Wipe(usize) }

pub open spec fn zeroed(bytes:Seq<u8>)->bool {
    forall|i:int| 0<=i<bytes.len() ==> #[trigger] bytes[i]==0
}
pub open spec fn seal_capacity(plain:nat,output:nat)->bool {
    plain<=65519 && output>=plain+16
}
pub open spec fn open_capacity(cipher:nat,output:nat)->bool {
    16<=cipher<=65535 && output>=cipher-16
}

/// Functional AEAD and native wipe premises, independently discharged by the
/// selected backend. The ghost trace records calls, not an information-flow
/// security claim. No conclusion about inaccessible native temporaries follows.
pub trait InPlace {
    spec fn calls(&self)->Seq<Call>;
    spec fn encrypted(key:Seq<u8>,nonce:u64,ad:Seq<u8>,plain:Seq<u8>)->Seq<u8>;
    spec fn decrypted(key:Seq<u8>,nonce:u64,ad:Seq<u8>,cipher:Seq<u8>)->Option<Seq<u8>>;

    fn encrypt(&mut self,key:&[u8;32],nonce:u64,ad:&[u8],bytes:&mut[u8],len:usize)
        requires len<=65519,old(bytes).len()==len+16,
        ensures final(bytes).len()==old(bytes).len(),
            final(bytes)@==Self::encrypted(key@,nonce,ad@,old(bytes)@.take(len as int)),
            final(self).calls()==old(self).calls().push(Call::Encrypt);
    fn decrypt(&mut self,key:&[u8;32],nonce:u64,ad:&[u8],bytes:&mut[u8])->(result:Option<usize>)
        requires 16<=old(bytes).len()<=65535,
        ensures final(bytes).len()==old(bytes).len(),
            final(self).calls()==old(self).calls().push(Call::Decrypt),
            match result {
                Some(n)=>n==old(bytes).len()-16
                    && Self::decrypted(key@,nonce,ad@,old(bytes)@)==Some(final(bytes)@.take(n as int)),
                None=>Self::decrypted(key@,nonce,ad@,old(bytes)@) is None,
            };
    fn wipe(&mut self,bytes:&mut[u8])
        ensures final(bytes).len()==old(bytes).len(),zeroed(final(bytes)@),
            final(self).calls()==old(self).calls().push(Call::Wipe(old(bytes).len()));
}

/// Capacity is checked before copying any plaintext or calling encryption.
/// With valid capacity, the result is exactly ciphertext || tag, and bytes
/// outside that result retain their initial values.
pub fn seal<P:InPlace>(p:&mut P,key:&[u8;32],nonce:u64,ad:&[u8],plain:&[u8],output:&mut[u8])
    ->(result:Option<usize>)
    ensures final(output).len()==old(output).len(),
        (result is Some)==seal_capacity(plain@.len(),old(output)@.len()),
        match result {
            Some(n)=>n==plain.len()+16
                && final(output)@.take(n as int)==P::encrypted(key@,nonce,ad@,plain@)
                && final(output)@.skip(n as int)==old(output)@.skip(n as int)
                && final(p).calls()==old(p).calls().push(Call::Encrypt),
            None=>final(output)@==old(output)@ && final(p).calls()==old(p).calls(),
        },
{
    if plain.len()>65519 || output.len()<plain.len()+16 {return None;}
    let n=plain.len()+16;
    let ghost before=output@;
    output[..plain.len()].copy_from_slice(plain);
    proof {
        assert(output@.take(plain.len() as int) =~= plain@);
        assert(output@.skip(n as int) =~= before.skip(n as int));
    }
    {
        let bounded=&mut output[..n];
        proof {assert(bounded@.take(plain.len() as int) =~= plain@);}
        p.encrypt(key,nonce,ad,bounded,plain.len());
        proof {assert(bounded@==P::encrypted(key@,nonce,ad@,plain@));}
    }
    proof {
        assert(output@.skip(n as int) =~= before.skip(n as int));
        assert(output@.take(n as int)==P::encrypted(key@,nonce,ad@,plain@));
        assert(p.calls()==old(p).calls().push(Call::Encrypt));
    }
    Some(n)
}

/// Allocate one staging buffer, preserving exact input bytes and order. Vec's
/// allocation semantics are the standard library premise used by this proof.
fn stage(cipher:&[u8])->(staging:Vec<u8>)
    requires cipher.len()<=65535,
    ensures staging@==cipher@,
{
    let mut staging=Vec::<u8>::with_capacity(cipher.len());
    let mut i=0usize;
    while i<cipher.len()
        invariant i<=cipher.len(),cipher.len()<=65535,staging@==cipher@.take(i as int),
        decreases cipher.len()-i,
    {
        staging.push(cipher[i]);
        i+=1;
        proof {assert(staging@ =~= cipher@.take(i as int));}
    }
    proof {assert(cipher@.take(i as int) =~= cipher@);}
    staging
}

/// The authenticated plaintext is copied from staging only after successful
/// decryption. Every initialized staging byte is wiped before it is dropped,
/// on success and authentication failure. Every rejection wipes the whole
/// caller's output; on success only the authenticated prefix is changed.
pub fn open<P:InPlace>(p:&mut P,key:&[u8;32],nonce:u64,ad:&[u8],cipher:&[u8],output:&mut[u8])
    ->(result:Option<usize>)
    ensures final(output).len()==old(output).len(),
        (result is Some)==(open_capacity(cipher@.len(),old(output)@.len())
            && P::decrypted(key@,nonce,ad@,cipher@) is Some),
        match result {
            Some(n)=>n==cipher.len()-16
                && P::decrypted(key@,nonce,ad@,cipher@)==Some(final(output)@.take(n as int))
                && final(output)@.skip(n as int)==old(output)@.skip(n as int)
                && final(p).calls()==old(p).calls()+seq![Call::Decrypt,Call::Wipe(cipher.len())],
            None=>zeroed(final(output)@)
                && final(p).calls()==old(p).calls()+if open_capacity(cipher@.len(),old(output)@.len()) {
                    seq![Call::Decrypt,Call::Wipe(cipher.len()),Call::Wipe(old(output).len())]
                } else {seq![Call::Wipe(old(output).len())]},
        },
{
    if cipher.len()<16 || cipher.len()>65535 || output.len()<cipher.len()-16 {
        p.wipe(output);
        proof {assert(p.calls() =~= old(p).calls()+seq![Call::Wipe(output.len())]);}
        return None;
    }
    let mut staging=stage(cipher);
    let staged=staging.as_mut_slice();
    proof {assert(staged@==cipher@);}
    let result=p.decrypt(key,nonce,ad,staged);
    match result {
        Some(n)=> {
            let ghost before=output@;
            output[..n].copy_from_slice(&staged[..n]);
            proof {
                assert(output@.take(n as int) =~= staged@.take(n as int));
                assert(output@.skip(n as int) =~= before.skip(n as int));
            }
            p.wipe(staged);
            proof {
                assert(zeroed(staged@));
                assert(p.calls() =~= old(p).calls()+seq![Call::Decrypt,Call::Wipe(cipher.len())]);
            }
            Some(n)
        },
        None=> {
            p.wipe(staged);
            proof {assert(zeroed(staged@));}
            p.wipe(output);
            proof {assert(p.calls() =~= old(p).calls()+seq![Call::Decrypt,Call::Wipe(cipher.len()),Call::Wipe(output.len())]);}
            None
        },
    }
}
}
