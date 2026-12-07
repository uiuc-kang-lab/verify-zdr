// Private contract for the service's two receipt operations. The public result
// contains only the size of the hash input and whether comparison ran.
verus! {
pub enum ReceiptOp { Hash(Seq<u8>), Compare(Seq<u8>, Seq<u8>) }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReceiptWork {pub hashed_bytes: usize, pub compared: bool}

pub trait ReceiptOperations: Digest + Sized {
    spec fn work(&self) -> Seq<ReceiptOp>;
    fn start() -> (s: Self) ensures s.work().len() == 0;
    fn hash_response(&mut self, data: &[u8]) -> (d: [u8;32])
        ensures d@ == Self::hash(data@), final(self).work() == old(self).work().push(ReceiptOp::Hash(data@));
    fn compare_receipt(&mut self, body: &[u8], digest: &[u8;32]) -> (b: bool)
        requires body.len() == 32,
        ensures b == (body@ == digest@),
            final(self).work() == old(self).work().push(ReceiptOp::Compare(body@,digest@));
}

pub open spec fn receipt_trace<H: Digest>(before:Seq<ReceiptOp>, ciphertext:Seq<u8>, body:Seq<u8>) -> Seq<ReceiptOp> {
    let hashed = before.push(ReceiptOp::Hash(ciphertext));
    if body.len() == 32 { hashed.push(ReceiptOp::Compare(body,H::hash(ciphertext))) } else { hashed }
}

fn check_service_receipt<H: ReceiptOperations>(ops:&mut H, ciphertext:&[u8], body:&[u8]) -> (out:(bool,ReceiptWork))
    requires 1 <= body.len() <= 32,
    ensures
        final(ops).work() == receipt_trace::<H>(old(ops).work(),ciphertext@,body@),
        out.0 == (body.len() == 32 && body@ == H::hash(ciphertext@)),
        out.1.hashed_bytes == ciphertext.len(), out.1.compared == (body.len() == 32),
{
    let digest = ops.hash_response(ciphertext);
    let compared = body.len() == 32;
    let accepted = compared && ops.compare_receipt(body,&digest);
    (accepted, ReceiptWork {hashed_bytes:ciphertext.len(),compared})
}

// This adapter executes the ordinary hash and the lane's verified equality
// check. Its private history exists only for verification.
pub struct MeasuredDigest<H:Digest> { log: Ghost<Seq<ReceiptOp>>, base: std::marker::PhantomData<H> }
impl<H:Digest> Digest for MeasuredDigest<H> {
    open spec fn hash(s:Seq<u8>) -> Seq<u8> {H::hash(s)}
    fn digest(s:&[u8]) -> (d:[u8;32]) {H::digest(s)}
}
impl<H:Digest> ReceiptOperations for MeasuredDigest<H> {
    closed spec fn work(&self) -> Seq<ReceiptOp> { self.log@ }
    fn start() -> (s:Self) { Self{log:Ghost(Seq::empty()),base:std::marker::PhantomData} }
    fn hash_response(&mut self,s:&[u8]) -> (d:[u8;32]) {
        let d = H::digest(s);
        self.log = Ghost(self.log@.push(ReceiptOp::Hash(s@)));
        d
    }
    fn compare_receipt(&mut self,b:&[u8],d:&[u8;32]) -> (out:bool) {
        let result = equal_digest(b,d);
        self.log = Ghost(self.log@.push(ReceiptOp::Compare(b@,d@)));
        result
    }
}

pub open spec fn work_effect<H:Digest>(previous:Option<Lane>, dispatch:bool, before:Seq<ReceiptOp>, after:Seq<ReceiptOp>, info:Option<ReceiptWork>) -> bool {
    if let Some(l) = previous {
        if dispatch && l.stage() == Stage::Reading(Phase::Receipt)
            && (l.read_cut() == Some(ReadStatus::Ready) || l.read_cut() == Some(ReadStatus::ShortReceipt)) {
            let c = l.held_response().unwrap();
            let b = l.prefix().skip(4);
            &&& after == receipt_trace::<H>(before,c,b)
            &&& info matches Some(w) && w.hashed_bytes == c.len() && w.compared == (b.len() == 32)
                && w.compared == (l.read_cut() == Some(ReadStatus::Ready))
        } else { before == after && info.is_none() }
    } else { before == after && info.is_none() }
}
}
