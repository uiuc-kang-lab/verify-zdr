// Causal cut at the last accepted byte of an addressed response header.
use super::*;
use scheduled_source::application_lane::{Side,Stage};
use scheduled_source::{Position,application_frame::{self,Phase}};

verus! {
pub struct Ticket {
    owner:Address,
    header:Seq<u8>,
    body:usize,
    emitted:Seq<u8>,
    complete:bool,
}
impl Ticket {
    pub closed spec fn owner(self)->Address {self.owner}
    pub closed spec fn header(self)->Seq<u8> {self.header}
    pub closed spec fn body(self)->usize {self.body}
    pub closed spec fn emitted(self)->Seq<u8> {self.emitted}
    pub closed spec fn complete(self)->bool {self.complete}
    pub open spec fn valid(self)->bool {
        self.body()<=61440 &&
            application_frame::header_has(self.header(),(self.body()+26) as usize)
    }
}
pub enum Dispatch<'r,C:noise_nk::Primitives> {
    Waiting(Peer<'r,C>),
    Sent(Result<(),Error>,Ghost<Ticket>),
}
pub fn advance<'r,G:TrafficOracle,P:PublicProjection,H:Digest,C:noise_nk::Primitives,I:Io>(
    source:&mut Source<'r,G,P,H>,board:&mut Board<'r>,seat:Seat<'r>,delivery:Transfer<usize>,
    peer:Peer<'r,C>,io:&mut I,
)->(out:(Outcome,Dispatch<'r,C>)) where G::Reply:SecondReply,
    requires old(source).core().valid(),fits(old(board).rows(),seat),
    ensures final(source).core().valid(),fits(final(board).rows(),seat),
        (out.1 is Sent)==(old(board).rows()[seat.index() as int].state==State::Waiting
            && (out.0 matches Outcome::Bytes(batch) && batch.len()>0)
            && final(source).core().position(Side::Server,seat.owner().1)==Position::Application(Stage::Writing(Phase::Response))
            && final(source).core().prefix(Side::Server,seat.owner().1).len()==4),
        match out.1 {
            Dispatch::Waiting(p)=>p==peer && *final(io)==*old(io) && final(board).rows()==old(board).rows(),
            Dispatch::Sent(result,w)=>{
                let t=w@;
                &&& t.valid() && t.owner()==seat.owner()
                &&& t.header()==final(source).core().prefix(Side::Server,seat.owner().1)
                &&& out.0 matches Outcome::Bytes(b) && b.len()>0 && t.header()==old(source).core().prefix(Side::Server,seat.owner().1)+b@
                &&& old(source).core().prefix(Side::Server,seat.owner().1).len()<4
                &&& t.complete()==result.is_ok() && final(board).rows()[seat.index() as int].state==State::Issued
                &&& t.emitted()==final(io).observed().skip(old(io).observed().len() as int)
                &&& result is Ok ==> peer.seat()==seat && t.emitted()==dummy_epoch::response(peer.ready(),t.body() as nat)
                    && final(io).observed()==old(io).observed()+t.emitted()
                &&& peer.seat()!=seat ==> result is Err && final(io).observed()==old(io).observed()
            },
        },
{
    let (written,permit)=source.write(board,seat,delivery);
    match permit {
        None=>(written,Dispatch::Waiting(peer)),
        Some(p)=>{
            let ghost n=p.body();
            let result=peer.answer(p,io);
            let ghost emitted=io.observed().skip(old(io).observed().len() as int);
            proof {
                if result.is_ok() {assert(emitted =~= dummy_epoch::response(peer.ready(),n as nat));}
            }
            let ghost t=Ticket{owner:seat.owner(),header:source.core().prefix(Side::Server,seat.owner().1),
                body:n,emitted,complete:result.is_ok()};
            (written,Dispatch::Sent(result,Ghost(t)))
        },
    }
}
}
