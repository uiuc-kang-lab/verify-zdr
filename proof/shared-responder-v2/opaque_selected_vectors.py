"""Exercise two physically separate checkpoint handlers with the actual anonymous model route."""
from pathlib import Path
import stage_opaque_vectors as peer

HERE=Path(__file__).resolve().parent
SOURCE=HERE/"opaque_selected_vectors.rs.in"
INPUTS=(Path(__file__),SOURCE)
EXPECTED="The eligible anonymous route matched two pinned model handlers on completion, rejection and causal cancellation"

def fixture(source):
    source=peer.enrolled.once(source,"    struct Challenger {",SOURCE.read_text()+"\n    struct Challenger {")
    a="    deferred_registered_cases::opaque_peers::run(&d);"
    return peer.enrolled.once(source,a,a+"\n    deferred_registered_cases::opaque_peers::selected_records(&weights,&model,d);"+'\n    println!("'+EXPECTED+'");')
