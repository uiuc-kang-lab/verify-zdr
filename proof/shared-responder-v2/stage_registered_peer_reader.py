"""Attach the registered peer's incremental receiver to the classified V2 source graph."""
from pathlib import Path
import stage_certified_socket as baseline

HERE=Path(__file__).resolve().parent
READER=HERE/'registered_peer_reader.rs'
BINDING=HERE/'peer_delivery_binding.rs.in'
CUT=Path(baseline.__file__).resolve().parents[1]/'native-partial-handshake-stop/cursor.rs'
INPUTS=(Path(__file__),READER,BINDING,CUT)

def attach(entries):
    effects=entries['confined_boundary'][0].with_name('effects.rs')
    baseline.add(effects,'pub open spec fn assigned_packet<',BINDING.read_text())
    root=entries['issued_outputs'][0]
    marker='pub mod first_publications;'
    root.write_text(baseline.joined.once(root.read_text(),marker,marker+'\npub mod registered_peer_reader;'))
    # Reuse exactly the native 52-byte prefix predicate, cut calculation and proof.
    src=CUT.read_text();start='pub open spec fn native_second_wire(';stop='pub open spec fn flight_progress('
    if src.count(start)!=1 or src.count(stop)!=1:raise ValueError('different native second-flight cursor')
    laws=src[src.index(start):src.index(stop)]
    dest=root.with_name(READER.name)
    if dest.exists():raise ValueError('a peer reader was already staged')
    dest.write_text(baseline.joined.once(READER.read_text(),'pub open spec fn active(',laws+'pub open spec fn active('))

CONTROLS=(
    ('misaddress_registered_peer_delivery','confined_boundary','effects.rs','effects::measured_prelude::owned','ExternalInitiator::delivery_binding',
     '{(self.ctx,self.pending.session.key,self.pending.first)}','{(0,self.pending.session.key,self.pending.first)}'),
    ('deliver_other_context_to_registered_reader','issued_outputs',READER.name,'registered_peer_reader','PeerReader::receive',
     'if ctx!=self.ctx{return false;}','if false{return false;}'),
    ('complete_registered_reader_on_unreceived_bytes','issued_outputs',READER.name,'registered_peer_reader','PeerReader::complete',
     'peer.complete(address,&key,&first,&packet)','peer.complete(address,&key,&first,&[0;48])'),
    ('complete_foreign_registered_reader','issued_outputs',READER.name,'registered_peer_reader','PeerReader::complete',
     'if ctx!=self.ctx{return None;}','if false{return None;}'),
    ('discard_registered_received_count','issued_outputs',READER.name,'registered_peer_reader','PeerReader::received_len',
     '{proof{self.frame.bounds();}self.length}','{proof{self.frame.bounds();}0}'),
    ('keep_registered_reader_after_eof','issued_outputs',READER.name,'registered_peer_reader','PeerReader::receive',
     'self.peer=None;','let _=applied;'),
)
