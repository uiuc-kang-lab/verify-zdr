"""Run a single enrolled registered peer and worker through independent socket buffers."""
from pathlib import Path
import check_peer_delivery as parent

HERE=Path(__file__).resolve().parent
CASES=HERE/'deferred_vectors.rs.in'
INPUTS=(Path(__file__),CASES)
EXPECTED='One registered Noise enrollment sealed after delivery, authenticated its addressed response and receipt, and rejected incomplete or altered streams'
once=parent.previous.joined.once

def fixture(source):
    source=once(source,'mod predicted {',CASES.read_text()+'\nmod predicted {')
    anchor='    predicted::peer_delivery_test::run(&d,&model);'
    return once(source,anchor,anchor+'\n    deferred_registered_cases::run(&d);\n    println!("'+EXPECTED+'");')
