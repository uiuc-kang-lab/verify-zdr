#[cfg(verus_keep_ghost)]
use first::flight_history::source as exact_handshake;
verus! {
pub trait TranscriptTransport:Transport {
    fn handshake_packets(&self)->(pair:[[u8;48];2])
        ensures self.transcript()==seq![pair[0]@,pair[1]@];
}
impl<X:confined_boundary::noise_nk::Primitives> TranscriptTransport for confined_boundary::noise_nk::Channel<X> {
    fn handshake_packets(&self)->(pair:[[u8;48];2]) {self.handshake_packets()}
}

fn split_packet(packet:&[u8;48])->(p:FirstFlight)
    ensures first::flight_history::wire(p)==packet@,
{
    let mut key=[0u8;32];
    let mut tag=[0u8;16];
    key.copy_from_slice(&packet[..32]);
    tag.copy_from_slice(&packet[32..]);
    assert(key@+tag@ =~= packet@);
    FirstFlight{key,tag}
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn published(&self)->Seq<(Call,FirstFlight)>{self.sessions.outputs()}
    pub closed spec fn exchanges(&self)->Seq<(Call,FirstFlight,Option<G::Reply>)>{self.sessions.exchanges()}
    pub open spec fn source_rows(&self,a:usize,c:usize,f:FirstFlight,s:FirstFlight)->bool {
        exact_handshake(self.published(),self.exchanges(),self.applications(),a,c,f,s)
    }
    pub open spec fn joins(&self,a:usize,c:usize,t:Seq<Seq<u8>>)->bool {
        exists|f:FirstFlight,s:FirstFlight| #[trigger] self.source_rows(a,c,f,s)
            && t==seq![first::flight_history::wire(f),first::flight_history::wire(s)]
    }
    fn joins_endpoints<C:TranscriptTransport,T:TranscriptTransport>(&self,a:usize,c:usize,client:&C,service:&T)->(ok:bool)
        requires self.valid(),
        ensures ok==(client.transcript()==service.transcript() && self.joins(a,c,client.transcript())),
    {
        let client_pair=client.handshake_packets();
        let service_pair=service.handshake_packets();
        let f=split_packet(&client_pair[0]);
        let s=split_packet(&client_pair[1]);
        let rf=split_packet(&service_pair[0]);
        let rs=split_packet(&service_pair[1]);
        proof {
            use first::flight_history::{equal_wire,wire};
            if client.transcript()==service.transcript() {equal_wire(f,rf); equal_wire(s,rs);}
            if self.joins(a,c,client.transcript()) {
                let (u,v)=choose|u:FirstFlight,v:FirstFlight| #[trigger] self.source_rows(a,c,u,v)
                    && client.transcript()==seq![wire(u),wire(v)];
                equal_wire(f,u); equal_wire(s,v);
                assert(self.source_rows(a,c,f,s));
            }
        }
        if !first::flight_history::equal_flight(f,rf) || !first::flight_history::equal_flight(s,rs) {return false;}
        if !self.sessions.matched_transcript(a,c,f,s){return false;}
        assert(self.source_rows(a,c,f,s));
        assert(client.transcript()==seq![first::flight_history::wire(f),first::flight_history::wire(s)]);
        true
    }
}
}
