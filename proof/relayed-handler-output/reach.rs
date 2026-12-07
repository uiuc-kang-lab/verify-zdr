use vstd::prelude::*;
use crate::{composition::Transport, duplex_response::pack, effects::{self, Emission, PublicKind}, interrupted_client_frames::frame_prefix};

verus! {

// Only the public framing of the first two attempted writes is needed here.
// The third attempted write may itself have returned an error.
pub proof fn third<T:Transport>(client_frames:Seq<Seq<u8>>, tx:Seq<u8>, sent:Seq<u8>, events:Seq<Emission<T>>)
    requires
        client_frames.len()==3,
        effects::prefix(pack(client_frames),sent.skip(tx.len() as int)),
        effects::trace_of(tx,sent,events), effects::permitted_trace(events), events.len()<=3,
        events.len()>0 ==> events[0] is Public && events[0]->Public_kind==PublicKind::Offer,
        events.len()>1 ==> events[1] is Public && events[1]->Public_kind==PublicKind::Handshake,
    ensures events.len()==3,
{
    if events.len()<3 {
        let wire=effects::framed(events);
        let n=choose|n:int| 0<=n<=wire.len() && sent==tx+wire.take(n);
        assert(sent.skip(tx.len() as int) =~= wire.take(n));
        assert(pack(client_frames) =~= wire.take(pack(client_frames).len() as int));
        let fields=if events.len()==2 {seq![events[0].bytes(),events[1].bytes()]}
            else if events.len()==1 {seq![events[0].bytes()]} else {Seq::empty()};
        if events.len()>0 {assert(events[0].permitted());}
        if events.len()==2 {
            assert(events[1].permitted());
            assert(events.drop_last() =~= seq![events[0]]);
            assert(events.drop_last().drop_last() =~= Seq::<Emission<T>>::empty());
            assert(fields.skip(1) =~= seq![events[1].bytes()]);
            assert(fields.skip(1).skip(1) =~= Seq::<Seq<u8>>::empty());
        } else if events.len()==1 {
            assert(events.drop_last() =~= Seq::<Emission<T>>::empty());
            assert(fields.skip(1) =~= Seq::<Seq<u8>>::empty());
        }
        reveal_with_fuel(effects::framed,3);
        reveal_with_fuel(pack,3);
        assert(wire =~= pack(fields));
        frame_prefix(client_frames,fields);
    }
}

}
